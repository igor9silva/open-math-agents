"""Run the independent graph-rebuilding search in second-radius slices."""

import argparse
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
import subprocess


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("executable", type=Path)
    parser.add_argument("directory", type=Path)
    parser.add_argument("--jobs", default=4, type=int)
    args = parser.parse_args()
    if args.jobs < 1:
        parser.error("--jobs must be positive")
    exe = args.executable.resolve()
    args.directory.mkdir(parents=True, exist_ok=True)

    def verify(task):
        t, radius = task
        mode = "--core" if t == 7 else "--max-core"
        output = args.directory / f"t{t}-r{radius:02d}.txt"
        expected = f"EXHAUSTED target_size 31 pairs {t} "
        if output.exists() and output.read_text().splitlines()[-1].startswith(expected):
            return
        pending = output.with_suffix(".running")
        with pending.open("w") as log:
            subprocess.run([exe, mode, "31", str(t), str(radius), str(radius)],
                           stdout=log, check=True)
        rows = pending.read_text().splitlines()
        assert rows[-1].startswith(expected)
        assert rows[-2].endswith(f"second range {radius} through {radius}")
        assert int(rows[-1].split()[-1]) == sum(s.startswith("WITNESS ") for s in rows)
        pending.replace(output)
        print(f"completed t={t} radius={radius}", flush=True)

    # Small second radii have the largest subtrees. Interleave the three
    # populations so that rare and common cases both make progress.
    tasks = [(t, r) for r in range(2, 51) for t in (7, 6, 5)]
    with ThreadPoolExecutor(args.jobs) as workers:
        list(workers.map(verify, tasks))


if __name__ == "__main__":
    main()
