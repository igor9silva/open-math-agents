#!/usr/bin/env python3
"""Build the listed research modules from sources and replay each proof object."""
import argparse
import hashlib
import os
from pathlib import Path
import shutil
import subprocess
import tempfile


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("project", type=Path, help="prepared formal-conjectures checkout")
    args = parser.parse_args()
    root = Path(__file__).resolve().parent
    project = args.project.resolve()
    rows = [line.split("\t") for line in (root / "modules.tsv").read_text().splitlines()]
    toolchain = (project / "lean-toolchain").read_text().strip()
    if toolchain != "leanprover/lean4:v4.33.1":
        raise SystemExit(f"Expected Lean 4.33.1 in {project}, found {toolchain}")
    with tempfile.TemporaryDirectory(prefix="erdos142-cyclic-44-") as fresh:
        build = Path(fresh)
        for name, digest, origin in rows:
            dest = build / f"{name}.lean"
            if origin != "local":
                raise ValueError(f"Unexpected external module {name}")
            shutil.copyfile(root / "lean" / dest.name, dest)
            if hashlib.sha256(dest.read_bytes()).hexdigest() != digest:
                raise SystemExit(f"Source digest mismatch for {name}")
        env = os.environ.copy()
        inherited = subprocess.check_output(["lake", "env", "printenv", "LEAN_PATH"],
                                            text=True, cwd=project).strip()
        env["LEAN_PATH"] = str(build) + os.pathsep + inherited
        binaries = {}
        for name in ("lean", "leanchecker"):
            binaries[name] = subprocess.check_output(["lake", "env", "which", name],
                                                     cwd=project, text=True).strip()
        for name, _, _ in rows:
            print(f"Checking {name}", flush=True)
            subprocess.run([binaries["lean"], "-j", "1", "-D", "Elab.async=false",
                            "-M", "7500", "-R", str(build), "-o", str(build / f"{name}.olean"),
                            str(build / f"{name}.lean")], cwd=project, env=env, check=True)
            subprocess.run([binaries["leanchecker"], "-v", name], cwd=project, env=env, check=True)
    print(f"Compiled and independently replayed all {len(rows)} modules.", flush=True)


if __name__ == "__main__":
    main()
