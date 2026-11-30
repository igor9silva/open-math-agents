"""Independently exhaust the translated optimizer families at k=45 and 46."""
from pathlib import Path
import subprocess
import tempfile

from verify_finite import execute, verify_witness


def check(binary, p, h, colors, offset):
    k = p + h
    n = colors * p + offset
    width = 2 * h - offset
    expected = {
        tuple(h + i * p - b for i in range(1, colors))
        for b in range(width)
    }
    rows = execute(binary, k, n, colors - 1, "all")
    if not rows or not rows[-1].startswith(f"exhausted k={k} n={n} budget={colors-1} nodes "):
        raise ValueError(f"Incomplete enumeration at k={k}, N={n}")
    witnesses = []
    for row in rows[:-1]:
        tag, *sites = row.split()
        if tag != "witness":
            raise ValueError(f"Unexpected search output at k={k}, N={n}")
        witness = tuple(map(int, sites))
        verify_witness(k, n, colors - 1, witness)
        witnesses.append(witness)
    if set(witnesses) != expected or len(witnesses) != len(expected):
        raise ValueError(f"Families disagree at k={k}, N={n}")
    return len(witnesses), sum(map(int, rows[-1].split(" nodes ")[1].split()))


def main():
    root = Path(__file__).resolve().parent
    cases = witnesses = nodes = 0
    with tempfile.TemporaryDirectory() as tmp:
        binary = Path(tmp) / "ordered"
        subprocess.run(["c++", "-O3", "-std=c++17", str(root / "ray_search.cpp"), "-o", str(binary)], check=True)
        for colors in range(9, 13):
            for offset in range(-1, 4):
                for h in (2, 3):
                    count, visited = check(binary, 43, h, colors, offset)
                    cases += 1
                    witnesses += count
                    nodes += visited
    print(f"Verified {witnesses} optimal sets in {cases} complete enumerations ({nodes} search nodes).")


if __name__ == "__main__":
    main()
