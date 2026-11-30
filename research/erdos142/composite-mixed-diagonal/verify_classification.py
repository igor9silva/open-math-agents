"""Enumerate and directly validate whole sets at the last colorable length."""
import argparse
from pathlib import Path
import subprocess
import tempfile
from verify_finite import verify_witness

ROOT = Path(__file__).resolve().parent
EXTRA = {
    7: [
        [2, 6, 15, 22, 29, 36, 43, 50],
        [2, 10, 15, 22, 29, 36, 43, 50],
        [6, 15, 22, 23, 29, 36, 43, 50],
        [8, 11, 18, 25, 32, 39, 46, 51],
        [8, 13, 20, 27, 34, 41, 48, 51],
        [9, 12, 19, 26, 33, 40, 47, 50],
        [9, 14, 15, 22, 29, 36, 43, 50],
        [9, 16, 23, 30, 36, 37, 44, 53],
        [9, 16, 23, 30, 37, 44, 45, 50],
        [9, 16, 23, 30, 37, 44, 49, 57],
        [9, 16, 23, 30, 37, 44, 53, 57],
    ],
    13: [
        [14, 21, 34, 47, 60, 73, 86, 99, 112, 125, 138, 151, 164, 171],
    ],
}

def read_witnesses(lines):
    groups = []
    for line in lines:
        fields = line.split()
        if fields[0] != "witness":
            raise ValueError(line)
        row = tuple(map(int,fields[1:]))
        if tuple(sorted(set(row))) != row:
            raise ValueError(row)
        groups.append(row)
    if len(set(groups)) != len(groups):
        raise ValueError("Enumerator repeated a witness")
    return set(groups)

def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--both",action="store_true",help="also enumerate with the ordered-hole program")
    parser.add_argument("--primes",type=int,nargs="+",default=[7,13,19,23,31,37,43],
                        help="admissible primes up to 59")
    args = parser.parse_args()
    with tempfile.TemporaryDirectory() as temp:
        band,ray = (Path(temp)/s for s in ("band","ray"))
        for target,source in [(band,"band_search.cpp"),(ray,"ray_search.cpp")]:
            subprocess.run(["c++","-std=c++17","-O3",str(ROOT/source),"-o",str(target)],check=True)
        for p in args.primes:
            k,n = p+2,p*(p+1)+2
            if p not in (7,13,19,23,31,37,43,47,53):
                raise ValueError("Unsupported composite diagonal")
            output = subprocess.check_output([str(band),str(p),"4","all"],text=True)
            actual = read_witnesses(output.splitlines())
            predicted = {tuple(sorted([c+i*p for i in range(1,p+1)]+[3-c+j*p]))
                         for c in (1,2) for j in range(p+2)}
            expected = predicted | {tuple(s) for s in EXTRA.get(p,[])}
            if len(predicted)!=2*(p+2) or actual!=expected:
                raise ValueError(f"Unexpected solution family at p={p}")
            for witness in actual:
                if len(witness)!=p+1:
                    raise ValueError(witness)
                verify_witness(k,n,p+1,witness)
            if args.both:
                output = subprocess.check_output([str(ray),str(k),str(n),str(p+1),"all"],text=True).splitlines()
                if not output[-1].startswith(f"exhausted k={k} n={n} budget={p+1} nodes ") or read_witnesses(output[:-1])!=actual:
                    raise ValueError(f"Independent enumeration disagrees at {p}")
            print(f"p={p}: {len(actual)} optimizers, {len(actual-predicted)} exceptional",flush=True)

if __name__=="__main__":
    main()
