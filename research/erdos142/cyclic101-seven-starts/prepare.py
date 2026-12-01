#!/usr/bin/env python3
"""Recreate the seven-start search and check its tree and Lean source hashes."""
import argparse
import hashlib
from pathlib import Path
import shutil
import subprocess
import sys


HERE = Path(__file__).resolve().parent
TREE_HASH = "672191464441452d0dd189505aa7eb56adc7de324514b8e94c488114a01c4aff"


def digest(path):
    with path.open("rb") as stream:
        value = hashlib.sha256()
        for block in iter(lambda: stream.read(1024 * 1024), b""):
            value.update(block)
    return value.hexdigest()


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("output", type=Path)
    args = parser.parse_args()
    work = args.output.resolve()
    lean = work / "lean"
    lean.mkdir(parents=True, exist_ok=True)
    producer, tree = work / "seven-search", work / "tree.txt"
    subprocess.run(["c++", "-O3", "-std=c++17", HERE / "produce.cpp", "-o", producer], check=True)
    subprocess.run([producer, tree], check=True)
    if digest(tree) != TREE_HASH:
        raise ValueError("the regenerated census differs")

    subprocess.run([sys.executable, HERE / "generate.py", tree, lean], check=True)
    entries = (HERE / "modules.tsv").read_text().splitlines()
    for entry in entries:
        name, expected, origin = entry.split("\t")
        result = lean / (name + ".lean")
        if origin == "local":
            shutil.copyfile(HERE / "lean" / result.name, result)
        elif origin == "parallel-triples-101":
            shutil.copyfile(HERE.parent / origin / result.name, result)
        elif origin != "generated":
            raise ValueError("unknown source location for " + name)
        if digest(result) != expected:
            raise ValueError("source mismatch for " + name)
    print(f"Checked the complete tree and all {len(entries)} Lean source digests.")


if __name__ == "__main__":
    main()
