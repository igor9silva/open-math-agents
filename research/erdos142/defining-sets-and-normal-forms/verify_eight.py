"""Regenerate and independently verify the unrestricted positive-clue searches."""
import argparse
import json
import os
from pathlib import Path
import shutil
import subprocess
import tempfile
from audit_positive import verify

def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--compiler",default="c++")
    parser.add_argument("--keep-trees",type=Path,help="retain the audited JSONL in a new file")
    args=parser.parse_args()
    if args.keep_trees and args.keep_trees.exists():
        parser.error("the requested output file already exists")
    root=Path(__file__).resolve().parent
    witnesses=json.loads((root/"defining_sets.json").read_text())
    reps=json.loads((root/"representatives.json").read_text())
    if set(witnesses)!={"5","7"}:
        raise ValueError("the two target indices must be 5 and 7")
    for i,row in witnesses.items():
        xs=row["eight"]
        if (len(xs)!=8 or len(set(xs))!=8 or any(not 0<=x<101 for x in xs)
                or int(row["representative"],0)!=int(reps[int(i)],0)):
            raise ValueError(f"invalid eight prescribed residues or target for class {i}")
    with tempfile.TemporaryDirectory(prefix="erdos142-positive-",
                                     dir=args.keep_trees.parent if args.keep_trees else None) as tmp:
        build=Path(tmp)
        program=build/"producer"
        subprocess.run([args.compiler,"-std=c++17","-O3",str(root/"producer.cpp"),"-o",str(program)],check=True)
        inputs=build/"roots.txt"
        inputs.write_text("".join(f"8 {i} {sum(1<<x for x in row['eight']):x}\n" for i,row in witnesses.items()))
        out=build/"trees.jsonl"
        subprocess.run([str(program),"31","1","8",str(inputs),str(out),"specified"],check=True)
        result=verify(out,witnesses,6000)
        counts={int(i):(row["ordinary"],row["exceptional"]) for i,row in result.items()}
        if counts!={5:(5202480,1),7:(6606645,1)}:raise ValueError(f"unexpected leaf counts {counts}")
        if args.keep_trees:
            try:
                os.link(out,args.keep_trees)
            except FileExistsError:
                raise
            except OSError:
                with out.open("rb") as src,args.keep_trees.open("xb") as dst:
                    shutil.copyfileobj(src,dst)
        print("Both eight-clue sets have exactly one free completion of size at least 31.")

if __name__=="__main__":
    main()
