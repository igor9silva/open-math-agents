"""Reconcile every forest receipt with the canonical words and the sixteen affine orbits."""
from argparse import ArgumentParser
from collections import Counter
import csv
from hashlib import sha256
import json
from pathlib import Path
import re
import subprocess
import tempfile

from orbit_slices import classify, representatives

FILES = ("producer.cpp", "PackedCertificate101.hpp", "color_extensions.cpp", "necklaces.cpp",
         "CheckSquareCertificates.cpp", "classify_parts.py")
VERSION = "a05e260be9623986aac0c2b82e5d3966e7b794723d1bdce2674cb5f25c29288c"
TABLE_HASH = "3f65a9e8eda76754def9c3323ddacda60ebd4a421e229467abe8426a4555df5e"
COLUMNS = ("part", "words", "leaves", "square", "whole", "recognized", "max_per_word", "bytes", "certificate_sha256")
INTEGER_COLUMNS = COLUMNS[:-1]
TOTALS = ("words","leaves","square","whole","recognized","bytes")
DIVISOR = 1021


def load_receipts(path):
    if path.is_file():
        with path.open(newline="") as stream:
            reader = csv.DictReader(stream, delimiter="\t")
            if tuple(reader.fieldnames) != COLUMNS:
                raise ValueError("unexpected published table schema")
            return [{k:int(v) if k in INTEGER_COLUMNS else v for k,v in row.items()} for row in reader]
    if len(list(path.glob("part-*.json"))) != DIVISOR:
        raise ValueError("the forest does not cover all partitions")
    rows = []
    for i in range(DIVISOR):
        row = json.loads((path/f"part-{i:05}.json").read_text())
        if row["source_sha256"] != VERSION or row["divisor"] != DIVISOR or row["part"] != i:
            raise ValueError(f"source version or partition mismatch for {i}")
        rows.append({k:row[k] for k in COLUMNS})
    return rows


def audit(source, model_file, rows, bitmap):
    version = sha256("".join(sha256((source/n).read_bytes()).hexdigest() for n in FILES).encode()).hexdigest()
    if version != VERSION or len(bitmap)!=2**22 or sha256(bitmap).hexdigest()!=TABLE_HASH:
        raise ValueError("forest sources or canonical-word bitmap differ from the audited version")
    roots = Counter()
    size_nine = 0
    for i,byte in enumerate(bitmap):
        while byte:
            low = byte & -byte
            w = 8*i + low.bit_length()-1
            byte -= low
            roots[w % DIVISOR] += 1
            size_nine += w.bit_count()==9
    if sum(roots.values())!=143926 or size_nine!=46185:
        raise ValueError("canonical word domain mismatch")
    known, _ = classify(representatives(model_file))
    positives = Counter()
    for word,images in known["by_word"].items():
        w=int(word)
        if not (bitmap[w//8] >> (w%8)) & 1:
            raise ValueError("positive affine image falls outside the normalized catalogue")
        positives[w % DIVISOR] += len(images)
    if [r["part"] for r in rows] != list(range(DIVISOR)):
        raise ValueError("incomplete or reordered partitions")
    for row in rows:
        i=row["part"]
        if (row["words"]!=roots[i] or row["recognized"]!=positives[i] or
            row["leaves"]!=sum(row[k] for k in ("square","whole","recognized")) or
            any(row[k]<0 for k in INTEGER_COLUMNS) or not 1<=row["max_per_word"]<=row["leaves"] or
            row["bytes"]<row["leaves"] or not re.fullmatch(r"[a-f0-9]{64}",row["certificate_sha256"])):
            raise ValueError(f"certificate and independent domain/orbit counts disagree for part {i}")
    totals={k:sum(r[k] for r in rows) for k in TOTALS}
    if totals["recognized"]!=868 or len(known["by_word"])!=564:
        raise ValueError("affine normalization mismatch")
    return dict(partitions=DIVISOR,source_sha256=VERSION,canonical_bitmap_sha256=TABLE_HASH,
                weight_nine_roots=size_nine,positive_words=len(known["by_word"]),
                affine_images=known["affine_images"],largest_tree_leaves=max(r["max_per_word"] for r in rows),
                **totals)


def main():
    root=Path(__file__).resolve().parent
    parser=ArgumentParser(description=__doc__)
    parser.add_argument("--source",type=Path,default=root/"forest")
    parser.add_argument("--models",type=Path,default=root/"windows"/"Representantes101.lean")
    parser.add_argument("--receipts",type=Path,default=root/"forest"/"partitions.tsv")
    parser.add_argument("--bitmap",type=Path,help="use an existing canonical-word bitmap, with a pinned digest")
    parser.add_argument("--export",type=Path,help="export the consolidated table and summary for independent review")
    args=parser.parse_args()
    rows=load_receipts(args.receipts)
    if args.bitmap:
        bitmap=args.bitmap.read_bytes()
    else:
        with tempfile.TemporaryDirectory() as d:
            build=Path(d)
            subprocess.run(["c++","-O3","-std=c++17",args.source/"necklaces.cpp","-o",build/"words"],check=True)
            data=subprocess.check_output([build/"words","list"],text=True,stderr=subprocess.DEVNULL)
            packed=bytearray(2**22)
            for line in data.splitlines():
                n,w=map(int,line.split())
                if w<0 or w>=2**25 or n!=w.bit_count():raise ValueError("invalid emitted word")
                if n<9:continue
                q,r=divmod(w,8)
                if (packed[q]>>r)&1:raise ValueError("duplicate canonical word")
                packed[q]|=1<<r
            bitmap=bytes(packed)
    totals=audit(args.source,args.models,rows,bitmap)
    if args.export:
        args.export.mkdir(parents=True,exist_ok=True)
        with (args.export/"partitions.tsv").open("w",newline="") as stream:
            writer=csv.DictWriter(stream,COLUMNS,delimiter="\t",lineterminator="\n")
            writer.writeheader()
            writer.writerows(rows)
        (args.export/"summary.json").write_text(json.dumps(totals,indent=2)+"\n")
    else:
        reference=root/"forest"
        if totals!=json.loads((reference/"summary.json").read_text()) or rows!=load_receipts(reference/"partitions.tsv"):
            raise ValueError("regenerated receipts or totals differ from the published results")
    print(json.dumps(totals,indent=2))


if __name__=="__main__":
    main()
