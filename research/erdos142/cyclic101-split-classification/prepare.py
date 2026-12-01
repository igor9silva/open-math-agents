#!/usr/bin/env python3
"""Rebuild four packed classification pages and their ordinary-kernel sources."""
import argparse
import hashlib
import json
from pathlib import Path
import shutil
import subprocess
import sys

from certificates import PAGES,generate

ROOT=Path(__file__).resolve().parent


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("output",type=Path)
    parser.add_argument("--archive",type=Path,default=ROOT.parent,help="research/erdos142 in the public archive")
    args=parser.parse_args()
    work,archive=args.output.resolve(),args.archive.resolve()
    work.mkdir(parents=True,exist_ok=True)
    earlier=archive/"cyclic101-first-classification-pages"
    subprocess.run([sys.executable,earlier/"prepare.py",work,"--archive",archive],check=True)
    lean=work/"lean"
    words=subprocess.check_output([work/"necklaces","--print"],text=True).splitlines()
    rows={p:[] for p in PAGES}
    for line in words:
        weight,word=map(int,line.split())
        if weight>=9 and word>>18 in rows:rows[word>>18].append(line)
    expected=json.loads((ROOT/"forests.json").read_text())
    for p,lines in rows.items():
        roots=work/f"words-{p}.txt"
        forest=work/f"page-{p}.bin"
        roots.write_text("\n".join(lines)+"\n")
        mode="packed-classification" if p==15 else "packed"
        subprocess.run([work/"producer","31","18","9",roots,forest,mode],check=True)
        if hashlib.sha256(forest.read_bytes()).hexdigest()!=expected[str(p)]["sha256"]:
            raise ValueError(f"packed page {p} differs")
    generated=generate(work,lean)
    for p,data in generated.items():
        if data["stats"]!=expected[p]["stats"]:
            raise ValueError(f"page {p} totals differ")
    for source in (ROOT/"lean").glob("*.lean"):
        shutil.copyfile(source,lean/source.name)
    manifest=(ROOT/"modules.tsv").read_text().splitlines()
    for line in manifest:
        name,expected_hash,_=line.split("\t")
        if hashlib.sha256((lean/(name+".lean")).read_bytes()).hexdigest()!=expected_hash:
            raise ValueError("Lean source mismatch: "+name)
    print(f"Matched four regenerated forests and {len(manifest)} source digests.")


if __name__=="__main__":
    main()
