#!/usr/bin/env python3
"""Reproduce the two complete nonempty pages of the 31-point classification."""
import argparse
import hashlib
import json
from pathlib import Path
import shutil
import subprocess


ROOT = Path(__file__).resolve().parent
FIELD = (1 << 101) - 1
EXPECTED = "46b7b936a6496b03b83992fcc6d429c6e110bb25b421866e7dd190fe03f289b5"


def write_tree(file, name, word, tree):
    branches = bytearray()
    lanes = [bytearray() for _ in range(9)]

    def visit(node):
        if isinstance(node[0], int):
            x, yes, no = node
            if not 0 <= x < 101:
                raise ValueError("invalid branch point")
            branches.append(x)
            visit(yes)
            visit(no)
            return
        kind, sites, *colors = node
        if kind not in ("G", "Q") or len(colors) != 6:
            raise ValueError("invalid leaf")
        branches.append(255)
        wide = kind == "G"
        possible = int(sites, 16)
        values = [FIELD if wide else 0, possible if wide else 0, 0 if wide else possible,
                  *(int(s, 16) for s in colors)]
        for lane, value in zip(lanes, values):
            lane.extend(value.to_bytes(16, "little"))

    def literal(value):
        return f'(certWord% "{value:x}")'

    visit(tree)
    mode, wide, square, *planes = [int.from_bytes(b, "little") for b in lanes]
    while planes and planes[-1] == 0:
        planes.pop()
    page = word >> 18
    lines = ["import RodadasComCache101", "import LiteraisDeCertificados101", f"namespace {name}",
             "open Erdos142Packed Erdos142QuarterForest Erdos142Streaming",
             "set_option maxHeartbeats 0", "set_option maxRecDepth 250000",
             "set_option exponentiation.threshold 3500000",
             f'private def f : Forest := (.root {word} (certTree% "{branches.hex()}"))',
             f"private def mode : ℕ := {literal(mode)}",
             "private def planes : List ℕ := [" + ",".join(map(literal, planes)) + "]",
             f"private def entry : Entry := ⟨f,mode,⟨{literal(wide)},planes⟩,⟨{literal(square)},planes⟩⟩",
             "private theorem ok : checksFast entry 30 17=true := by decide +kernel",
             f"def guard : Exclusion 30 17 18 {page} := guardOf entry 30 17 {page}",
             "  (by rw [←checksFast_eq]; exact ok)",
             "#print axioms guard", f"end {name}"]
    file.write_text("\n".join(lines) + "\n")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("output", type=Path)
    parser.add_argument("--archive", type=Path, default=ROOT.parent, help="research/erdos142 directory")
    args = parser.parse_args()
    work, archive = args.output.resolve(), args.archive.resolve()
    lean = work / "lean"
    lean.mkdir(parents=True, exist_ok=True)
    code = archive / "cyclic101-final-certificates" / "forest"
    for tool in ("necklaces", "producer"):
        subprocess.run(["c++", "-O3", "-std=c++17", code / (tool + ".cpp"), "-o", work / tool], check=True)
    words = subprocess.check_output([work / "necklaces", "--print"], text=True).splitlines()
    selected = []
    for row in words:
        weight, word = map(int, row.split())
        if weight >= 9 and word >> 18 in (22, 25):
            selected.append(row)
    (work / "roots.txt").write_text("\n".join(selected) + "\n")
    forest = work / "forest.jsonl"
    subprocess.run([work / "producer", "31", "18", "9", work / "roots.txt", forest], check=True)
    if hashlib.sha256(forest.read_bytes()).hexdigest() != EXPECTED:
        raise ValueError("certificate forest mismatch")
    for i, line in enumerate(forest.read_text().splitlines()):
        word, tree = json.loads(line)
        name = f"FlorestaM31G{i:03}PaginasIniciais"
        write_tree(lean / (name + ".lean"), name, word, tree)
    rows = (ROOT / "modules.tsv").read_text().splitlines()
    for row in rows:
        name, expected, origin = row.split("\t")
        path = lean / (name + ".lean")
        if origin != "generated":
            directory = ROOT if origin == "local" else archive / origin
            shutil.copyfile(directory / "lean" / path.name, path)
        if hashlib.sha256(path.read_bytes()).hexdigest() != expected:
            raise ValueError("Lean source mismatch: " + name)
    print(f"Matched the forest and all {len(rows)} Lean source digests.")


if __name__ == "__main__":
    main()
