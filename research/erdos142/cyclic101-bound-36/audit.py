#!/usr/bin/env python3
"""Replay packed forests with the independent C++ reader for the original classification."""
import argparse
import hashlib
from pathlib import Path
import re
import subprocess


ROOT = Path(__file__).resolve().parent
READER = "0488edf9c6443936ed465204742e92a0a043ceef40bac009b19b83c060e68566"
# Size excluded (or classified), square quota, quartic quota, roots, leaves, explicit placements.
CASES = {
    "upper36": (37, 21, 11, 49834, 3602656, 0),
    "upper35": (36, 21, 11, 49834, 5302770, 0),
    "rosters": (31, 18, 9, 869, 5777029, 14),
}


def replace_once(source, old, new):
    if source.count(old) != 1:
        raise ValueError("the independent reader differs at " + old)
    return source.replace(old, new)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("case", choices=CASES)
    parser.add_argument("prepared", type=Path, help="directory containing the regenerated page-*.bin")
    parser.add_argument("--archive", type=Path, default=ROOT.parent)
    args = parser.parse_args()
    work = args.prepared.resolve()
    reader = args.archive.resolve() / "cyclic101-final-certificates/forest/CheckSquareCertificates.cpp"
    raw = reader.read_bytes()
    if hashlib.sha256(raw).hexdigest() != READER:
        raise ValueError("independent reader source digest mismatch")
    target, square, quarter, roots, leaves, explicit = CASES[args.case]
    source = raw.decode()
    if args.case == "rosters":
        # The original reader partitions by the remainder of the word. Here the
        # two pages use its high bits. Restrict its independent census accordingly.
        source = replace_once(source, 'require(w % divisor == part, "word in wrong part");',
                              'require((w >> 18) == 14 || (w >> 18) == 18, "word outside the two pages");')
        source = replace_once(source, "if (__builtin_popcount(w) < minimumQuarter) continue;",
                              "if ((w >> 18) != 14 && (w >> 18) != 18) continue;\n"
                              "            if (__builtin_popcount(w) < minimumQuarter) continue;")
    else:
        source = replace_once(source, "static constexpr int quota=18, target=31, minimumQuarter=9;",
                              f"static constexpr int quota={square}, target={target}, minimumQuarter={quarter};")
        # Six bit planes encode labels up to 63; the larger caps can exceed 32.
        source = replace_once(source, "std::array<Mask,32> labels{};", "std::array<Mask,64> labels{};")
        source = replace_once(source, "if (instruction == 254) {",
                              'require(instruction != 254, "positive leaf in a negative certificate");\n'
                              "                if (instruction == 254) {")
    cpp = work / ("read-" + args.case + ".cpp")
    exe = work / ("read-" + args.case)
    cpp.write_text(source)
    subprocess.run(["c++", "-O3", "-std=c++17", cpp, "-o", exe], check=True)

    files = sorted(work.glob("page-*.bin"), key=lambda p: int(p.stem.split("-")[1]))
    if args.case == "rosters":
        files = [work / "page-14.bin", work / "page-18.bin"]
    process = subprocess.run([exe, "0", "1", *[f.name for f in files]], cwd=work, text=True,
                             stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    print(process.stdout, end="", flush=True)
    process.check_returncode()
    pattern = r"all (\d+) roots and (\d+) leaves checked \((\d+) square, (\d+) whole, (\d+) explicit\)"
    totals = re.search(pattern, process.stdout)
    if not totals:
        raise ValueError("missing final audit record")
    root_count, leaf_count, sq, whole, recognized = map(int, totals.groups())
    if (root_count, leaf_count, recognized) != (roots, leaves, explicit) or sq + whole + recognized != leaves:
        raise ValueError("audit totals differ")
    print("Independent root census, every tree path, every omitted site, every equal-color pair "
          "and all final bounds passed.")


if __name__ == "__main__":
    main()
