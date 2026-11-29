#!/usr/bin/env python3
"""Build the listed research modules from sources and replay each proof object."""
import argparse
import hashlib
import os
from pathlib import Path
import shutil
import subprocess
import tempfile
from urllib.request import urlopen


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("project", type=Path, help="prepared formal-conjectures checkout")
    parser.add_argument("--community-sources", type=Path,
                        help="use a directory containing the pinned external Lean files")
    args = parser.parse_args()
    root = Path(__file__).resolve().parent
    project = args.project.resolve()
    rows = [line.split("\t") for line in (root / "modules.tsv").read_text().splitlines()]
    toolchain = (project / "lean-toolchain").read_text().strip()
    if toolchain != "leanprover/lean4:v4.33.1":
        raise SystemExit(f"Expected Lean 4.33.1 in {project}, found {toolchain}")
    with tempfile.TemporaryDirectory(prefix="erdos142-smoothness-") as fresh:
        build = Path(fresh)
        for name, digest, origin in rows:
            dest = build / f"{name}.lean"
            if origin == "local":
                shutil.copyfile(root / "lean" / dest.name, dest)
            elif args.community_sources:
                shutil.copyfile(args.community_sources / dest.name, dest)
            else:
                with urlopen(origin, timeout=60) as response:
                    dest.write_bytes(response.read())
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
            # The enumeration at width 20 can exceed Lean's 7.5 GB interpreter guard.
            memory = "16000" if name in {"WagstaffAte20", "IntervaloW21"} else "7500"
            subprocess.run([binaries["lean"], "-j", "1", "-D", "Elab.async=false",
                            "-M", memory, "-R", str(build), "-o", str(build / f"{name}.olean"),
                            str(build / f"{name}.lean")], cwd=project, env=env, check=True)
            subprocess.run([binaries["leanchecker"], "-v", name], cwd=project, env=env, check=True)
    print(f"Compiled and independently replayed all {len(rows)} modules.", flush=True)


if __name__ == "__main__":
    main()
