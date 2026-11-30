"""Enumerate the 9,9,9,4 slice and independently check every reported set."""
import argparse
from concurrent.futures import ThreadPoolExecutor, as_completed
from hashlib import sha256
import json
from pathlib import Path
import re
import subprocess
from tempfile import TemporaryDirectory


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("sources", type=Path, help="directory containing color_extensions.cpp and necklaces.cpp")
    parser.add_argument("output", type=Path)
    parser.add_argument("--parts", type=int, default=61)
    parser.add_argument("--jobs", type=int, default=2)
    parser.add_argument("--cap", type=int, default=25, help="maximum permitted occupancy of any quartic translate")
    args = parser.parse_args()
    if args.parts < 1 or not 1 <= args.jobs <= 8 or not 1 <= args.cap <= 25:
        parser.error("invalid search settings")
    here = Path(__file__).resolve().parent
    sources = args.sources.resolve()
    cpp = here / "three_quarters.cpp"
    version = sha256(b"".join(p.read_bytes() for p in (
        cpp,sources/"color_extensions.cpp",sources/"necklaces.cpp",Path(__file__)))).hexdigest()
    out = args.output.resolve() / f"{version[:16]}-{args.cap}-{args.parts}"
    out.mkdir(parents=True,exist_ok=True)
    subgroup = [pow(16,i,101) for i in range(25)]
    classes = [{(1<<j)*x%101 for x in subgroup} for j in range(4)]

    with TemporaryDirectory(prefix="three-quarters-") as fresh:
        work = Path(fresh)
        solver = work/"search"
        catalog = work/"necklaces"
        for source,binary in ((cpp,solver),(sources/"necklaces.cpp",catalog)):
            subprocess.run(["c++","-O3","-std=c++17","-I",str(sources),str(source),"-o",str(binary)],check=True)
        words = subprocess.run([str(catalog),"list"],capture_output=True,check=True,text=True).stdout.splitlines()
        words = [int(s.split()[1]) for s in words if s.startswith("9 ")]
        if len(set(words)) != len(words) or len(words)!=46185:
            raise ValueError("unexpected catalogue")
        q = work/"nine.txt"
        q.write_text("".join(f"9 {w}\n" for w in words))
        slices = [[] for _ in range(args.parts)]
        for word in words:
            slices[word%args.parts].append(word)

        def check(part):
            dest = out/f"{part:04}.json"
            if dest.exists():
                record=json.loads(dest.read_text())
            else:
                data=subprocess.run([solver,q,str(part),str(args.parts),str(args.cap)],
                                    capture_output=True,check=True,text=True)
                summary=re.findall(r"^part (\d+)/(\d+) cap (\d+) roots (\d+) nodes (\d+) solutions (\d+) cap_overflows (\d+)$",
                                   data.stdout,re.M)
                if len(summary)!=1:
                    raise ValueError("missing unique result for part "+str(part))
                number,parts,cap,roots,nodes,count,overflow=map(int,summary[0])
                found=[list(map(int,s.split()[1:])) for s in data.stdout.splitlines() if s.startswith("solution ")]
                if (number,parts,cap,roots,count)!=(part,args.parts,args.cap,len(slices[part]),len(found)):
                    raise ValueError("result disagrees with catalogue or solution count")
                record={"source_sha256":version,"part":part,"cap":cap,"roots":roots,"nodes":nodes,
                        "root_digest":sha256(str(slices[part]).encode()).hexdigest(),"solutions":found,
                        "cap_overflows":overflow}
            if (record["source_sha256"]!=version or record["part"]!=part or record["cap"]!=args.cap
                    or record["roots"]!=len(slices[part])
                    or record["root_digest"]!=sha256(str(slices[part]).encode()).hexdigest()):
                raise ValueError("invalid result identity")
            checked=[]
            for row in record["solutions"]:
                word,*points=row
                A=set(points)
                altword=sum(1<<i for i,x in enumerate(subgroup) if x in A)
                if (len(A)!=len(points) or len(A)!=31 or not A<=set(range(1,101)) or altword!=word
                        or word not in slices[part] or [len(A & B) for B in classes]!=[9,9,9,4]):
                    raise ValueError("solution has the wrong occupancies")
                if any((2*b-a)%101 in A and (3*b-2*a)%101 in A for a in A for b in A if a!=b):
                    raise ValueError("solution contains a four-term progression")
                peak=max(sum((x-t)%101 in B for x in A) for t in range(101) for B in classes)
                if peak>args.cap: raise ValueError("solution exceeds the translated cap")
                checked.append(peak)
            if len({tuple(row) for row in record["solutions"]})!=len(checked):
                raise ValueError("duplicate solution")
            record["quartic_peaks"]=checked
            if not dest.exists():
                tmp=dest.with_suffix(".tmp")
                tmp.write_text(json.dumps(record,indent=2)+"\n")
                tmp.replace(dest)
            return record

        with ThreadPoolExecutor(max_workers=args.jobs) as pool:
            done=[]
            for future in as_completed([pool.submit(check,n) for n in range(args.parts)]):
                done.append(future.result())
                print(f"{len(done)}/{args.parts} part {done[-1]['part']}: {done[-1]['roots']} roots, "
                      f"{len(done[-1]['solutions'])} solutions",flush=True)
        total=sum(r["roots"] for r in done)
        if total!=46185: raise ValueError("incomplete exhaustive enumeration")
        findings={"source_sha256":version,"cap":args.cap,"roots":total,"nodes":sum(r["nodes"] for r in done),
                  "solutions":sorted(row for r in done for row in r["solutions"]),
                  "quartic_peaks":sorted(k for r in done for k in r["quartic_peaks"])}
        (out/"complete.json").write_text(json.dumps(findings,indent=2)+"\n")
        print("Complete:",total,"roots,",len(findings["solutions"]),"sets,",findings["quartic_peaks"],flush=True)


if __name__=="__main__":
    main()
