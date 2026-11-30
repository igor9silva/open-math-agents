"""Reproduce the affine incidence table, the minimum cover and the finite exclusions."""
import argparse
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile


HERE = Path(__file__).resolve().parent


def read(path):
    return json.loads(path.read_text())


def run(*args):
    subprocess.run(args, check=True)


def compare_file(fresh, expected):
    if fresh.read_bytes() != expected.read_bytes():
        raise ValueError(f"{fresh.name} differs from the published result")


def reproduce(out, models_only):
    run(sys.executable, HERE / "orbit_slices.py", HERE / "Representantes101.lean", out)
    for name in ("positive-roots.txt", "affine-placements.json"):
        compare_file(out / name, HERE / name)
    receipt = HERE / "reconciled.json"
    if not models_only:
        compiler = os.environ.get("CXX", "c++")
        for source, program in (("producer.cpp", "produce"), ("check_selected.cpp", "check")):
            run(compiler, "-O3", "-std=c++17", HERE / source, "-o", out / program)
        forest = out / "positive-trees.bin"
        run(out / "produce", "31", "18", "9", out / "positive-roots.txt", forest,
            "packed-classification")
        run(out / "check", out / "positive-roots.txt", forest)
        receipt = out / "reconciled.json"
        run(sys.executable, HERE / "reconcile.py", out / "affine-placements.json",
            forest, receipt)
        expected = read(HERE / "reconciled.json")
        if read(receipt) != expected:
            raise ValueError("the regenerated tree digest or a per-word count differs")
    output = out / "six-tests.json"
    run(sys.executable, HERE / "cover_words.py", out / "affine-placements.json", receipt, output)
    compare_file(output, HERE / output.name)
    if not models_only:
        print("All 564 colored trees and all 868 explicitly reconstructed sets agree.")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--models-only", action="store_true",
                        help="recompute the affine images and covering/packing bounds; reuse the recorded tree costs")
    parser.add_argument("--out", type=Path,
                        help="retain the regenerated files in a new directory (about 1.5 GB for the full check)")
    args = parser.parse_args()
    if args.out:
        args.out.mkdir(parents=True, exist_ok=False)
        reproduce(args.out.resolve(), args.models_only)
    else:
        with tempfile.TemporaryDirectory() as temp:
            reproduce(Path(temp), args.models_only)
