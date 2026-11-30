"""Recheck the cyclic 101-window capacity curve, narrow configurations and affine overlaps."""
from argparse import ArgumentParser
import json
import os
from pathlib import Path
import subprocess
import tempfile

from window_audit import analyse


def main():
    parser=ArgumentParser(description=__doc__)
    parser.add_argument("--search",choices=("sample","all"),help="repeat exhaustive C++ search, including every plateau")
    parser.add_argument("--directory",type=Path,default=Path(__file__).resolve().parent/"windows")
    args=parser.parse_args()
    root=args.directory
    data=analyse(root)
    if data!=json.loads((root/"resultados.json").read_text()):
        raise ValueError("affine overlaps, witness or window profile mismatch")
    if any(entry["one_point_extensions"] for entry in data["tight"].values()):
        raise ValueError("a displayed maximal set is extendible")
    print("All 102 capacities indexed, all displayed witnesses and affine comparisons agree.",flush=True)
    if not args.search:return
    top=66 if args.search=="all" else 30
    rows=[tuple(map(int,l.split())) for l in (root/"profile101.txt").read_text().splitlines()][:top]
    with tempfile.TemporaryDirectory() as d:
        build=Path(d)
        subprocess.run([os.environ.get("CXX","c++"),"-O3","-std=c++17",root/"width_profile.cpp","-o",build/"profile"],check=True)
        witnesses=build/"witnesses.txt"
        witnesses.write_text("".join(f"{w} {mask}\n" for w,k,mask,n in rows))
        profile=subprocess.check_output([build/"profile","101",str(top),"--witnesses",witnesses],text=True)
        parsed=[tuple(map(int,l.split())) for l in profile.splitlines()]
        if [r[:3] for r in parsed]!=[r[:3] for r in rows]:raise ValueError("exhaustive window profile mismatch")
        if args.search=="all":
            for w in (58,62,66):
                census=subprocess.check_output([build/"profile","101",str(w),"--count",root/"profile101.txt"],text=True)
                if census.splitlines()!=(root/f"optimal{w}.txt").read_text().splitlines():
                    raise ValueError(f"exhaustive census mismatch for width {w}")
        print(f"Exhaustive search through width {top} agrees.",flush=True)


if __name__=="__main__":main()
