"""Reproduce the finite checks for Conjecture 4.1 of Maran et al."""
import argparse
import subprocess
import tempfile
from pathlib import Path

ROOT = Path(__file__).resolve().parent
CASES = (7, 13, 19, 23, 31, 37, 43)

def verify_witness(k, n, budget, values):
    holes = set(values)
    if len(holes) != len(values) or len(holes) > budget or not all(1 <= x <= n for x in holes):
        raise ValueError(f"Invalid witness at length {k}")
    selected = sum(1 << (x-1) for x in holes)
    for d in range(1, (n-1)//(k-1)+1):
        first = sum(1 << (i*d) for i in range(k))
        for a in range(n-(k-1)*d):
            if not selected & (first << a):
                raise ValueError(f"Uncovered progression at length {k}, start {a+1}, step {d}")

def execute(path, *args):
    return subprocess.check_output([str(path), *map(str,args)], text=True).splitlines()

def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--both", action="store_true",
                        help="also run the independent ordered-hole search on the six primes up to 37")
    parser.add_argument("--ray43", action="store_true", help="also run the ordered-hole search at 43")
    args = parser.parse_args()
    with tempfile.TemporaryDirectory() as temp:
        band, ray = (Path(temp)/name for name in ("band","ray"))
        for src, target in ((ROOT/"band_search.cpp",band),(ROOT/"ray_search.cpp",ray)):
            subprocess.run(["c++","-O3","-std=c++17",str(src),"-o",str(target)],check=True)
        for p in CASES:
            k, n = p+2, p*(p+1)+3
            verify_witness(k,n-1,p+1,[1]+[2+i*p for i in range(1,p+1)])
            control = execute(band,p,4)
            if not (len(control)==2 and control[0].startswith(f"found {k} ")):
                raise ValueError(f"Band search failed the positive control at {p}")
            verify_witness(k,n-1,p+1,list(map(int,control[1].split())))
            proof = execute(band,p,5)
            if len(proof)!=1 or not proof[0].startswith(f"exhausted {k} "):
                raise ValueError(f"Band search did not exhaust the target at {p}")
            print(f"p={p}, w2({k};{k})={n}. {proof[0]}",flush=True)
            if (args.both and p<=37) or (args.ray43 and p==43):
                result=execute(ray,k,n,p+1)
                if len(result)!=1 or not result[0].startswith(f"exhausted k={k} n={n} budget={p+1} nodes "):
                    raise ValueError(f"Ordered-hole search did not exhaust the target at {p}")
                nodes=sum(map(int,result[0].split(" nodes ")[1].split()))
                print(f"  Ordered-hole search visited {nodes:,} states.",flush=True)

if __name__ == "__main__":
    main()
