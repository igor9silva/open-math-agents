"""Independently check the four point lists, their fibres, and the Lean data."""
import json
from pathlib import Path
import re

HERE = Path(__file__).resolve().parent
P = 3259
N = 9777
EXPECTED = ((1090,7744),(1091,7882),(1092,8016),(1104,9704))


def check(row):
    k, w = row["size"],row["width"]
    points = row["points"]
    if (row["modulus"] != N or sorted(set(points)) != points or len(points) != k
            or points[0] != 0 or points[-1] != w-1 or not 0 < w <= N):
        raise ValueError("unexpected witness parameters")
    coset = int(row["coset"])
    assert 0 <= coset < 6
    low = {pow(3,coset,P)*pow(x,6,P) % P for x in range(P)}
    assert len(low) == 544
    absolute = {(row["start"]+x) % N for x in points}
    if any(sum(v in absolute for v in (r,r+P,r+2*P)) != 2 for r in low):
        raise ValueError("an ordinary fibre does not contain exactly two sites")
    if sorted(v for v in absolute if v % P not in low) != sorted(row["extra"]):
        raise ValueError("incorrect outsider list")
    S = set(points)
    for x in S:
        for y in S:
            if x!=y and (2*y-x)%N in S and (3*y-2*x)%N in S:
                raise ValueError(f"four-term progression starting with {x} and {y}")
    name = f"Construcao{k}Em{w}"
    source = (HERE/"lean"/(name+".lean")).read_text()
    words = re.findall(r"^def word : ℕ := (0x[0-9a-f]+)$",source,re.MULTILINE)
    if len(words)!=1 or int(words[0],16) != sum(1 << v for v in points):
        raise ValueError("the Lean bit word differs from the point list")
    print(f"{k} sites, width {w}, {len(row['extra'])} outsiders, {k*(k-1)} ordered pairs checked")


if __name__ == "__main__":
    cases = json.loads((HERE/"witnesses.json").read_text())
    assert [(r["size"],r["width"]) for r in cases] == list(EXPECTED)
    for row in cases:
        check(row)
