#!/usr/bin/env python3
"""Regenerate the packed forests and exact Lean sources for either recorded bound."""
import argparse
from collections import defaultdict
import hashlib
import json
from pathlib import Path
import shutil
import subprocess
import sys


HERE = Path(__file__).resolve().parent


def digest(path):
    value = hashlib.sha256()
    with path.open("rb") as stream:
        for chunk in iter(lambda: stream.read(1024 * 1024), b""):
            value.update(chunk)
    return value.hexdigest()


def write_group(folder, page, name, trees, leaves, cert, bound):
    terms = []
    lanes = [bytearray() for _ in range(11)]
    for record in trees:
        terms.append(f'(.root {record.word} (certTree% "{record.tree.hex()}"))')
        initial = sum(1 << x for j, x in enumerate(cert.QUARTICS) if record.word >> j & 1)
        pending = [(initial, cert.QUARTIC_MASK ^ initial)]
        count = 0
        for site in record.tree:
            present, absent = pending.pop()
            if site == 255:
                lanes[0].extend(present.to_bytes(16, "little"))
                lanes[1].extend(absent.to_bytes(16, "little"))
                count += 1
            else:
                if site >= 101 or (present | absent) >> site & 1:
                    raise ValueError(f"invalid split in word {record.word}")
                pending.append((present, absent | (1 << site)))
                pending.append((present | (1 << site), absent))
        if pending or count != record.rows:
            raise ValueError("tree and certificate have different row counts")
        mode, sites, planes = record.slice(0, record.rows)
        columns = [mode, mode & sites, sites & ~mode, *planes, *([0] * (6 - len(planes)))]
        for lane, column in zip(lanes[2:], columns):
            lane.extend(column.to_bytes(16 * record.rows, "little"))
    if len(lanes[0]) != 16 * leaves:
        raise ValueError(f"unexpected number of leaves for {name}")
    present, absent, mode, wide, narrow, *colors = [int.from_bytes(b, "little") for b in lanes]
    while colors and not colors[-1]:
        colors.pop()
    literal = cert.wordlit
    namespace = {35: "Erdos142UpperThirtyFive", 36: "Erdos142UpperThirtySix"}[bound]
    lines = [
        "import CompactForests", f"namespace {name}",
        f"open {namespace} Erdos142QuarterForest Erdos142Packed",
        "open Erdos142Streaming (layoutChecksFast)", "set_option maxHeartbeats 0",
        "set_option maxRecDepth 150000", "set_option exponentiation.threshold 3500000",
        "private def f : Forest := " + cert.balanced(terms, "Forest.join"),
        f"private def t : Layout := ⟨{leaves},{literal(present)},{literal(absent)}⟩",
        f"private def mode : ℕ := {literal(mode)}",
        "private def colors : List ℕ := [" + ",".join(map(literal, colors)) + "]",
        f"private def wide : Sheet := ⟨{literal(wide)}, colors⟩",
        f"private def narrow : Sheet := ⟨{literal(narrow)}, colors⟩",
        "private theorem paths : forestLayout f=t := by decide +kernel",
        f"private theorem checks : layoutChecksFast t mode wide narrow {bound} 20 = true := by decide +kernel",
        f"def guard : Exclusion {bound} 20 18 {page} := certify f t mode wide narrow _ _ paths checks",
        "#print axioms guard", f"end {name}",
    ]
    (folder / (name + ".lean")).write_text("\n".join(lines) + "\n")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("output", type=Path)
    parser.add_argument("--archive", type=Path, default=HERE.parent, help="research/erdos142 directory")
    parser.add_argument("--bound", type=int, choices=(35, 36), default=36, help="35 selects the partially replayed follow-up")
    args = parser.parse_args()
    release = HERE if args.bound == 36 else HERE / "next-bound"
    work, archive = args.output.resolve(), args.archive.resolve()
    lean = work / "lean"
    lean.mkdir(parents=True, exist_ok=True)
    marker = work / "certificate-bound.txt"
    if marker.is_file() and marker.read_text().strip() != str(args.bound):
        parser.error("use separate output directories for the two bounds")
    marker.write_text(str(args.bound) + "\n")
    sys.path.insert(0, str(archive / "cyclic101-split-classification"))
    import certificates as cert

    sources = archive / "cyclic101-final-certificates" / "forest"
    for exe in ("producer", "necklaces"):
        subprocess.run(["c++", "-O3", "-std=c++17", sources / (exe + ".cpp"), "-o", work / exe], check=True)
    words = subprocess.check_output([work / "necklaces", "--print"], text=True).splitlines()
    pages = defaultdict(list)
    for line in words:
        weight, word = map(int, line.split())
        if weight >= 11:
            pages[word >> 18].append(line)
    forests = json.loads((release / "forests.json").read_text())
    schedule = json.loads((release / "schedule.json").read_text())
    if set(map(str, pages)) != set(forests) or set(forests) != set(schedule):
        raise ValueError("canonical pages differ")
    for page, rows in sorted(pages.items()):
        expected = forests[str(page)]
        if len(rows) != expected["roots"]:
            raise ValueError(f"unexpected root count on page {page}")
        roots, forest = work / f"words-{page}.txt", work / f"page-{page}.bin"
        roots.write_text("\n".join(rows) + "\n")
        subprocess.run([work / "producer", str(args.bound + 1), "21", "11", roots, forest, "packed"], check=True)
        if digest(forest) != expected["sha256"]:
            raise ValueError(f"unexpected packed certificate on page {page}")
        records = iter(cert.records(forest))
        for name, leaves, tree_count in schedule[str(page)]:
            group = [next(records) for _ in range(tree_count)]
            write_group(lean, page, name, group, leaves, cert, args.bound)
        if next(records, None) is not None:
            raise ValueError("trailing certificate records")
        print(f"Regenerated page {page}: {len(rows)} roots, {expected['leaves']} leaves.", flush=True)
    modules = (release / "modules.tsv").read_text().splitlines()
    for line in modules:
        name, expected, origin = line.split("\t")
        output = lean / (name + ".lean")
        if origin != "generated":
            source = release if origin == "local" else archive / origin
            shutil.copyfile(source / "lean" / output.name, output)
        if digest(output) != expected:
            raise ValueError("source mismatch: " + name)
    print(f"Matched all {len(forests)} forests and {len(modules)} Lean source digests.")


if __name__ == "__main__":
    main()
