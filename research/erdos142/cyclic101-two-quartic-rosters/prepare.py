#!/usr/bin/env python3
"""Regenerate the two forests, identify all positive leaves, and prepare the Lean sources."""
import argparse
from collections import Counter
import hashlib
import json
from pathlib import Path
import re
import shutil
import subprocess
import sys


HERE = Path(__file__).resolve().parent
PAGES = (14, 18)
FIELD = (1 << 101) - 1
QUARTICS = [pow(16, i, 101) for i in range(25)]
SQUARES = sum(1 << x for x in {i * i % 101 for i in range(1, 101)})


def digest(path):
    h = hashlib.sha256()
    with path.open("rb") as stream:
        for block in iter(lambda: stream.read(1024 * 1024), b""):
            h.update(block)
    return h.hexdigest()


def catalogue(lean, roots):
    source = (lean / "Representantes101.lean").read_text()
    table = re.search(r"def masks : List ℕ := \[([\d,\s]+)\]", source)
    masks = list(map(int, table[1].split(",")))
    if len(masks) != 16 or any(m.bit_count() != 31 for m in masks):
        raise ValueError("unexpected catalogue")
    found = {page: {} for page in PAGES}
    for index, mask in enumerate(masks):
        points = [x for x in range(101) if mask >> x & 1]
        for u in range(1, 101):
            scaled = sum(1 << (u * x % 101) for x in points)
            for v in range(101):
                moved = ((scaled << v) | (scaled >> (101 - v))) & FIELD
                if (moved & SQUARES).bit_count() < 18:
                    continue
                word = sum(((moved >> x) & 1) << j for j, x in enumerate(QUARTICS))
                page = word >> 18
                if page in roots and word in roots[page]:
                    found[page].setdefault(moved, [index, u, v, word])
    return found


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("output", type=Path)
    parser.add_argument("--archive", type=Path, default=HERE.parent)
    parser.add_argument("--base", type=Path, help="already regenerated output of cyclic101-split-classification/prepare.py")
    args = parser.parse_args()
    work, archive = args.output.resolve(), args.archive.resolve()
    previous = archive / "cyclic101-split-classification"
    base = args.base.resolve() if args.base else work
    lean = work / "lean"
    lean.mkdir(parents=True, exist_ok=True)
    if not args.base:
        subprocess.run([sys.executable, previous / "prepare.py", base, "--archive", archive], check=True)

    for line in (HERE / "modules.tsv").read_text().splitlines():
        name, expected, origin = line.split("\t")
        dest = lean / (name + ".lean")
        source = (HERE if origin == "local" else base) / "lean" / dest.name
        if source != dest:
            shutil.copyfile(source, dest)
        if digest(dest) != expected:
            raise ValueError("source mismatch: " + name)
    sys.path.insert(0, str(previous))
    from certificates import records

    words = subprocess.check_output([base / "necklaces", "--print"], text=True).splitlines()
    roots = {page: {} for page in PAGES}
    for line in words:
        weight, word = map(int, line.split())
        page = word >> 18
        if weight >= 9 and page in roots:
            roots[page][word] = line
    found = catalogue(lean, roots)
    serialized = {str(p): {str(m): v for m, v in sets.items()} for p, sets in found.items()}
    if serialized != json.loads((HERE / "placements.json").read_text()):
        raise ValueError("the independently enumerated affine models differ")
    recorded = json.loads((HERE / "forests.json").read_text())
    for page in PAGES:
        words_file, forest = work / f"words-{page}.txt", work / f"page-{page}.bin"
        words_file.write_text("\n".join(roots[page].values()) + "\n")
        subprocess.run([base / "producer", "31", "18", "9", words_file, forest, "packed-classification"], check=True)
        seen = set()
        positive = Counter()
        leaves = 0
        for record in records(forest):
            if record.word not in roots[page] or record.word in seen:
                raise ValueError("unexpected or repeated root")
            seen.add(record.word)
            leaves += record.rows
            if 254 in record.tree:
                row = 0
                for branch in record.tree:
                    if branch == 254:
                        _, model, _ = record.slice(row, 1)
                        if found[page].get(model, [None])[-1] != record.word:
                            raise ValueError("unrecognized positive leaf")
                        positive[model] += 1
                    if branch >= 254:
                        row += 1
                if row != record.rows:
                    raise ValueError("invalid row count")
        expected = recorded[str(page)]
        if (seen != set(roots[page]) or positive != Counter({m: 1 for m in found[page]})
                or len(seen) != expected["roots"] or leaves != expected["leaves"]
                or sum(positive.values()) != expected["positive"] or digest(forest) != expected["sha256"]):
            raise ValueError(f"page {page} differs from its published transcript")
        print(f"Page {page}: {len(seen)} roots, {leaves} leaves, {len(positive)} distinct normalized placements.", flush=True)


if __name__ == "__main__":
    main()
