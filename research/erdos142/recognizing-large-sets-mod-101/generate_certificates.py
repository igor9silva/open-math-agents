"""Regenerate all 123 packed Lean modules and check them against their recorded hashes."""
import argparse
from concurrent.futures import ProcessPoolExecutor
from hashlib import sha256
import json
from pathlib import Path
import subprocess
import tempfile

from encode_certificates import encode_root

ROOT = Path(__file__).resolve().parent


def generate_group(args):
    group, binary, scratch, output = args
    rows = group["roots"]
    specified = group["name"] == "OnzePositivos"
    inputs = scratch / (group["name"] + ".txt")
    trees = scratch / (group["name"] + ".jsonl")
    lines = []
    for row in rows:
        core = int(row["core"], 16)
        line = f"{core.bit_count()} {row['key']}"
        if specified:
            line += f" {core:x}"
        lines.append(line)
    inputs.write_text("\n".join(lines) + "\n")
    subprocess.run([binary, "31", "1", "1", inputs, trees,
                    "specified" if specified else "classify"], check=True)
    with trees.open("rb") as src:
        digest = sha256()
        for line in src:
            digest.update(line)
    if digest.hexdigest() != group["tree_sha256"]:
        raise ValueError("unexpected tree digest for " + group["name"])
    with trees.open() as stream:
        for row, line in zip(rows, stream, strict=True):
            key, tree = json.loads(line)
            if key != row["key"]:
                raise ValueError("unexpected root order")
            encode_root(row, tree, output)
            print(group["name"], key, row["leaves"], "leaves checked", flush=True)
    return sum(len(row["pieces"]) for row in rows)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--output", type=Path, default=ROOT/"lean")
    parser.add_argument("--jobs", type=int, choices=(1, 2), default=1)
    args = parser.parse_args()
    output = args.output.resolve()
    output.mkdir(exist_ok=True, parents=True)
    groups = json.loads((ROOT/"roots.json").read_text())
    with tempfile.TemporaryDirectory(prefix="mod101-certificates-") as work:
        scratch = Path(work)
        binary = scratch/"producer"
        subprocess.run(["c++", "-std=c++17", "-O3", str(ROOT/"producer.cpp"), "-o", binary], check=True)
        with ProcessPoolExecutor(max_workers=args.jobs) as pool:
            counts = list(pool.map(generate_group, [(group, binary, scratch, output) for group in groups]))
    if counts != [92, 31]:
        raise ValueError(f"Unexpected certificate counts {counts}")
    print("All 123 generated Lean sources match the replayed editions.", flush=True)


if __name__ == "__main__":
    main()
