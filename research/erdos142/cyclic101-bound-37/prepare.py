#!/usr/bin/env python3
"""Rebuild the inputs to the ordinary Lean kernel from a deterministic forest."""
import argparse
import hashlib
import json
from pathlib import Path
import shutil
import subprocess


ROOT = Path(__file__).resolve().parent
FIELD = (1 << 101) - 1
QUARTER = [pow(16, i, 101) for i in range(25)]
QUARTER_MASK = sum(1 << x for x in QUARTER)
FOREST_SHA256 = "a2a7fc11406fca77783b1fc0cfec04c70eb46a6caab92c05ec53ccee8e2d4f59"


def digest(path):
    with path.open("rb") as stream:
        result = hashlib.sha256()
        for chunk in iter(lambda: stream.read(1024 * 1024), b""):
            result.update(chunk)
    return result.hexdigest()


def word_term(value):
    if value.bit_length() <= 1024:
        return hex(value)
    chunks = (value.bit_length() + 1023) // 1024
    shift = 1024 * (chunks // 2)
    low = value & ((1 << shift) - 1)
    return f"({word_term(low)} ||| ({word_term(value >> shift)} <<< {shift}))"


def join(trees):
    if len(trees) == 1:
        return trees[0]
    middle = len(trees) // 2
    return f"(.join {join(trees[:middle])} {join(trees[middle:])})"


def write_group(folder, name, page, expected_leaves, roots):
    lanes = [bytearray() for _ in range(11)]

    def tree_term(tree, present, absent):
        if isinstance(tree[0], str):
            scope, possible_hex, *colors_hex = tree
            if scope not in ("G", "Q") or len(colors_hex) != 6:
                raise ValueError("unrecognized leaf")
            possible = int(possible_hex, 16)
            wide = scope == "G"
            words = [present, absent, FIELD if wide else 0,
                     possible if wide else 0, 0 if wide else possible,
                     *(int(s, 16) for s in colors_hex)]
            for lane, word in zip(lanes, words):
                lane.extend(word.to_bytes(16, "little"))
            return ".stop"
        site, yes, no = tree
        if not 0 <= site < 101 or (present | absent) & (1 << site):
            raise ValueError("invalid branch")
        return (f"(.fork 0 {site} {tree_term(yes, present | 1 << site, absent)} "
                f"{tree_term(no, present, absent | 1 << site)})")

    trees = []
    for word, tree in roots:
        if word >> 18 != page:
            raise ValueError("incorrect page")
        present = sum(1 << x for i, x in enumerate(QUARTER) if word >> i & 1)
        trees.append(f"(.root {word} {tree_term(tree, present, QUARTER_MASK ^ present)})")
    if len(lanes[0]) != 16 * expected_leaves:
        raise ValueError("leaf count mismatch")
    present, absent, mode, wide, narrow, *colors = [int.from_bytes(b, "little") for b in lanes]
    while colors and colors[-1] == 0:
        colors.pop()
    lines = ["import FlorestaDeBlocos101", f"namespace {name}",
             "open Erdos142Packed Erdos142QuarterForest", "set_option maxHeartbeats 0",
             "set_option maxRecDepth 250000", "set_option exponentiation.threshold 3500000",
             "private def f : Forest := " + join(trees),
             f"private def t : Layout := ⟨{expected_leaves},{word_term(present)},{word_term(absent)}⟩",
             f"private def mode : ℕ := {word_term(mode)}",
             "private def planes : List ℕ := [" + ",".join(map(word_term, colors)) + "]",
             f"private def wide : Sheet := ⟨{word_term(wide)},planes⟩",
             f"private def localSheet : Sheet := ⟨{word_term(narrow)},planes⟩",
             "private theorem paths : forestLayout f=t := by decide +kernel",
             "private theorem flat : spin t.rows mode 1=mode := by decide +kernel",
             "private theorem whole : sheetChecks t.rows t.present t.absent mode 37 wide := by decide +kernel",
             "private theorem part : sheetChecks t.rows t.present t.absent (squareScope t.rows mode) 21 localSheet := by decide +kernel",
             f"def guard : Exclusion 37 21 18 {page} :=",
             "  certifiedForest f t mode wide localSheet _ _ _ _ paths flat whole part",
             "#print axioms guard", f"end {name}"]
    (folder / (name + ".lean")).write_text("\n".join(lines) + "\n")


def make_forest(archive, output):
    code = archive / "cyclic101-final-certificates" / "forest"
    for tool in ("necklaces", "producer"):
        subprocess.run(["c++", "-O3", "-std=c++17", code / (tool + ".cpp"),
                        "-o", output / tool], check=True)
    with (output / "words.txt").open("w") as words:
        subprocess.run([output / "necklaces", "--print"], stdout=words, check=True)
    forest = output / "forest.jsonl"
    subprocess.run([output / "producer", "38", "22", "11", output / "words.txt", forest], check=True)
    return forest


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("output", type=Path, help="directory for generated Lean sources and certificates")
    parser.add_argument("--archive", type=Path, default=ROOT.parent,
                        help="the research/erdos142 directory containing the two companion packages")
    parser.add_argument("--forest", type=Path, help="use a previously generated, hash-checked forest")
    args = parser.parse_args()
    out, archive = args.output.resolve(), args.archive.resolve()
    lean = out / "lean"
    lean.mkdir(parents=True, exist_ok=True)
    forest = args.forest or make_forest(archive, out)
    if digest(forest) != FOREST_SHA256:
        raise ValueError("forest digest mismatch")
    with forest.open() as stream:
        for row in (ROOT / "groups.tsv").read_text().splitlines():
            name, page, roots, leaves = row.split("\t")
            write_group(lean, name, int(page), int(leaves),
                        (json.loads(next(stream)) for _ in range(int(roots))))
        if stream.read(1):
            raise ValueError("unconsumed tree")
    rows = (ROOT / "modules.tsv").read_text().splitlines()
    for row in rows:
        name, expected, origin = row.split("\t")
        destination = lean / (name + ".lean")
        if origin != "generated":
            directory = ROOT if origin == "local" else archive / origin
            shutil.copyfile(directory / "lean" / destination.name, destination)
        if digest(destination) != expected:
            raise ValueError("source digest mismatch: " + name)
    print(f"Matched the forest and all {len(rows)} Lean source digests.")


if __name__ == "__main__":
    main()
