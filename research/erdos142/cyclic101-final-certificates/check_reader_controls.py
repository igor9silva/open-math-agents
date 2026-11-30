"""Reproduce one complete C++ proof tree, then test a false model and missing roots."""
from argparse import ArgumentParser
from hashlib import sha256
from pathlib import Path
import os
import struct
import subprocess
import tempfile


WORD = 2845283
WORD_LIMIT = 1 << 25


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--source", type=Path, default=Path(__file__).resolve().parent / "forest")
    args = parser.parse_args()
    with tempfile.TemporaryDirectory() as work:
        work = Path(work)
        for src, name in (("producer.cpp", "produce"), ("CheckSquareCertificates.cpp", "check")):
            subprocess.run([os.environ.get("CXX", "c++"), "-std=c++17", "-O3",
                            args.source / src, "-o", work / name], check=True)
        (work / "roots.txt").write_text(f"{WORD.bit_count()} {WORD}\n")
        subprocess.run([work / "produce", "31", "18", "9", "roots.txt",
                        "tree.bin", "packed-classification"], cwd=work, check=True,
                       stdout=subprocess.DEVNULL)
        data = bytearray((work / "tree.bin").read_bytes())
        magic, word, count, scope, planes = struct.unpack_from("<5I", data)
        if (magic, word, count, scope, planes) != (0x31435041, WORD, 19705, 0, 5):
            raise ValueError("unexpected record header")
        valid = subprocess.run([work / "check", str(WORD), str(WORD_LIMIT), "tree.bin"],
                               cwd=work, check=True, capture_output=True, text=True)
        if "all 1 roots and 19705 leaves checked" not in valid.stdout or "10 explicit" not in valid.stdout:
            raise ValueError("the valid single-root control did not match the known counts")
        digest = sha256(data).hexdigest()
        if digest != "94232a3fda4d9717ddf26b376c65cd15f665d8dd42667f03be1c20b5347be5cf":
            raise ValueError("the regenerated tree differs from the one read by Lean")
        print(valid.stdout.strip().splitlines()[-1])
        print("SHA-256 of the original tree:", digest)

        # Column one contains the actual 101-bit set at each explicit solution.
        end_of_tree = 20 + 2 * count - 1
        instructions = data[20:end_of_tree]
        first_solution = instructions.index(254)
        row = instructions[:first_solution].count(255)
        data[end_of_tree + 16 * (count + row)] ^= 1
        (work / "false-model.bin").write_bytes(data)
        for part, divisor, file, reason in (
            (WORD, WORD_LIMIT, "false-model.bin", "unrecognized or unforced solution"),
            (WORD % 1021, 1021, "tree.bin", "missing admissible quartic word"),
        ):
            result = subprocess.run([work / "check", str(part), str(divisor), file],
                                    cwd=work, capture_output=True, text=True)
            if result.returncode != 1 or result.stderr.strip() != reason:
                raise ValueError(f"{file}: expected rejection for {reason}")
            print("Rejected:", reason)


if __name__ == "__main__":
    main()
