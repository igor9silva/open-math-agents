"""Rebuild the fourteen small ordered-hole certificates for the full profile."""
import argparse
import re
import subprocess
import tempfile
from pathlib import Path

from regenerate_classification import solve
from separation_domains import Game, structure
from verify_finite import verify_witness

ROOT = Path(__file__).resolve().parent
PAIRS = [(p, c) for p in (7, 13, 23) for c in range((p + 7) // 2, p + 1)]


def regenerate(p, colors, source_dir):
    k = p + 2
    n = colors * p + 3
    rows = colors - 2
    width = n + 1 - rows * k
    holes = [2 + i * p for i in range(1, colors)]
    verify_witness(k, n, colors - 1, holes)
    sentinel = 1 << n
    full = (1 << (n + 1)) - 1
    column = sum(1 << (x - 1) for x in holes)
    game = Game(k, k, 140, full_rows=rows, tail_width=width,
                extra_edges=[(0, 0, sentinel), (1, 0, full ^ column ^ sentinel)])
    module = source_dir / f"UmaSobra{p}Cores{colors}.lean"
    encoded = re.findall(r"\(family \d+ \d+ \d+ (\d+) \d+\) (\d+) (0x[0-9a-f]+)=true", module.read_text())
    if len(encoded) != rows + 1:
        raise ValueError(f"Expected {rows + 1} placements in {module.name}")
    total = 0
    for pos, (a, length, numeral) in enumerate(encoded):
        if int(a) != pos:
            raise ValueError(f"Repeated or missing placement in {module.name}")
        proof = solve(game, structure(rows + 1, pos, rows), 80)
        code = 0
        for start, step in reversed(proof):
            if not (0 <= start < 2048 and 0 <= step < 64):
                raise ValueError("Action exceeds the certificate radix")
            code = (code << 17) + (step << 11) + start
        if len(proof) != int(length) or code != int(numeral, 16):
            raise ValueError(f"Certificate mismatch at p={p}, c={colors}, placement={pos}")
        total += len(proof)
    return total, holes


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--lean", type=Path, default=ROOT / "lean")
    parser.add_argument("--enumerate", action="store_true", help="also enumerate all optimal supports independently")
    args = parser.parse_args()
    total = 0
    with tempfile.TemporaryDirectory() as directory:
        ray = Path(directory) / "ray"
        if args.enumerate:
            subprocess.run(["c++", "-O3", "-std=c++17", str(ROOT / "ray_search.cpp"), "-o", str(ray)], check=True)
        for p, colors in PAIRS:
            actions, holes = regenerate(p, colors, args.lean)
            total += actions
            if args.enumerate:
                n = colors * p + 3
                result = subprocess.run([str(ray), str(p + 2), str(n), str(colors - 1), "all"],
                                        capture_output=True, text=True, check=True)
                rows = result.stdout.splitlines()
                witnesses = [list(map(int, row.split()[1:])) for row in rows if row.startswith("witness ")]
                if witnesses != [holes] or not rows[-1].startswith(f"exhausted k={p+2} n={n} budget={colors-1} nodes "):
                    raise ValueError(f"Independent enumeration disagrees at p={p}, c={colors}")
            print(f"p={p} c={colors} placements={colors-1} actions={actions}", flush=True)
    print(f"Matched all {total} actions across {len(PAIRS)} parameter pairs.")


if __name__ == "__main__":
    main()
