"""Reproducible, independent certificate audit for all canonical 31-set starting words."""
from concurrent.futures import ThreadPoolExecutor, as_completed
from hashlib import sha256
import argparse
import json
from pathlib import Path
import re
import subprocess
import tempfile
from time import monotonic

ROOT = Path(__file__).resolve().parent
SOURCES = ("producer.cpp","PackedCertificate101.hpp","color_extensions.cpp","necklaces.cpp",
           "CheckSquareCertificates.cpp","classify_parts.py")


def file_digest(path):
    digest = sha256()
    with path.open("rb") as source:
        while block := source.read(2**20):
            digest.update(block)
    return digest.hexdigest()


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--parts",type=int,default=1021)
    parser.add_argument("--part",type=int,action="append")
    parser.add_argument("--jobs",type=int,default=1)
    args = parser.parse_args()
    if not 1 <= args.parts <= 65535 or not 1 <= args.jobs <= 8:
        parser.error("invalid part or worker count")
    parts = list(range(args.parts)) if args.part is None else sorted(set(args.part))
    if any(i<0 or i>=args.parts for i in parts):
        parser.error("index outside partition")
    version = sha256("".join(file_digest(ROOT/n) for n in SOURCES).encode()).hexdigest()
    receipts = ROOT/f"results-{args.parts}-{version[:16]}"
    receipts.mkdir(exist_ok=True)
    with tempfile.TemporaryDirectory(prefix="build-",dir=ROOT) as tmp:
        build=Path(tmp)
        for source,name in (("producer.cpp","produce"),("CheckSquareCertificates.cpp","audit"),
                            ("necklaces.cpp","words")):
            subprocess.run(["c++","-std=c++17","-O3",ROOT/source,"-o",build/name],check=True)
        catalogue=build/"words.txt"
        with catalogue.open("w") as out:
            subprocess.run([build/"words","list"],stdout=out,stderr=subprocess.DEVNULL,check=True)
        words=[(size,w) for size,w in (map(int,line.split()) for line in catalogue.read_text().splitlines())
               if size>=9]
        if len(words)!=143926 or len({w for _,w in words})!=len(words):
            raise ValueError("unexpected size of quartic catalogue")
        groups=[[] for _ in range(args.parts)]
        for size,w in words:
            groups[w%args.parts].append((size,w))

        def check(i):
            result=receipts/f"part-{i:05}.json"
            if result.exists():
                row=json.loads(result.read_text())
                if row["source_sha256"]!=version or row["part"]!=i or row["words"]!=len(groups[i]):
                    raise ValueError("bad existing receipt")
                return row
            start=monotonic()
            with tempfile.TemporaryDirectory(prefix=f"part-{i}-",dir=build) as d:
                temp=Path(d)
                inp=temp/"roots.txt"
                inp.write_text("".join(f"{s} {w}\n" for s,w in groups[i]))
                data=temp/"trees.bin"
                gen=subprocess.run([build/"produce","31","18","9",inp,data,"packed-classification"],
                                   capture_output=True,text=True,check=True)
                verdict=subprocess.run([build/"audit",str(i),str(args.parts),data],
                                       capture_output=True,text=True)
                if verdict.returncode:
                    raise RuntimeError(f"part {i} failed: {verdict.stderr.strip()}")
                summary=re.search(r"all (\d+) roots and (\d+) leaves checked \((\d+) square, (\d+) whole, (\d+) explicit\)",verdict.stdout)
                totals=re.search(r"roots (\d+) leaves (\d+) square (\d+) global (\d+) maximum per root (\d+)",gen.stdout)
                marked=re.search(r"exception markers (\d+)",gen.stdout)
                if not (summary and totals and marked):
                    raise ValueError("incomplete receipt")
                n,leaves,square,whole,recognized=map(int,summary.groups())
                if (n,leaves,square,whole)!=tuple(map(int,totals.groups()[:4])) or n!=len(groups[i]) or recognized!=int(marked[1]) or leaves!=square+whole+recognized:
                    raise ValueError("reader and producer disagree")
                row=dict(part=i,divisor=args.parts,words=n,leaves=leaves,square=square,whole=whole,
                         recognized=recognized,max_per_word=int(totals[5]),bytes=data.stat().st_size,
                         certificate_sha256=file_digest(data),source_sha256=version,seconds=round(monotonic()-start,2))
            temporary=result.with_suffix(".tmp")
            temporary.write_text(json.dumps(row,indent=2)+"\n")
            temporary.replace(result)
            return row

        totals={k:0 for k in ("words","leaves","square","whole","recognized","bytes")}
        with ThreadPoolExecutor(max_workers=args.jobs) as pool:
            for number,future in enumerate(as_completed([pool.submit(check,i) for i in parts]),1):
                row=future.result()
                for key in totals:
                    totals[key]+=row[key]
                print(f"{number}/{len(parts)} part {row['part']}: {row['words']} roots, {row['leaves']} leaves, "
                      f"{row['recognized']} explicit, {row['seconds']} seconds",flush=True)
        if len(parts)==args.parts and totals["words"]!=143926:
            raise ValueError("incomplete full catalogue")
        print(json.dumps(totals),flush=True)


if __name__=="__main__":
    main()
