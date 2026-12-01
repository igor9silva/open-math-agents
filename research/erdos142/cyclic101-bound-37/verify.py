#!/usr/bin/env python3
"""Compile the selected source closure, then replay each module with LeanChecker."""
import argparse
from concurrent.futures import FIRST_COMPLETED, ThreadPoolExecutor, wait
from graphlib import TopologicalSorter
import hashlib
import os
from pathlib import Path
import re
import subprocess
import tempfile

from prepare import digest


ROOT = Path(__file__).resolve().parent
MAIN = "TrintaESetePorBlocos"
PINS = {
    "lake-manifest.json": "c8ffc0d59f492007162fe54c68396e4b9f2f305fcf69210a7fbaf0b18fcd8cd9",
    "FormalConjecturesForMathlib/Combinatorics/AP/Basic.lean": "62f0a0987d49c5dbfd7b4f82a4f3dd4faba7ad545c676df06d0cda009567b5c3",
    "FormalConjectures/ErdosProblems/142.lean": "7ed339a865dc0d03894b67915c8215c2a02286221f2f5eac79e43ad7d6b22de5",
}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("project", type=Path, help="built formal-conjectures checkout at 9097e2f")
    parser.add_argument("prepared", type=Path, help="output directory of prepare.py")
    parser.add_argument("--target", default=MAIN, help="last module to compile")
    parser.add_argument("--manifest", type=Path, default=ROOT / "modules.tsv",
                        help="source hashes for this certificate or a companion result")
    parser.add_argument("--jobs", type=int, default=1)
    parser.add_argument("--memory-mb", type=int, default=16000, help="Lean memory limit per process")
    args = parser.parse_args()
    if min(args.jobs, args.memory_mb) < 1:
        parser.error("jobs and memory must be positive")
    project, prepared = args.project.resolve(), args.prepared.resolve()
    if (project / "lean-toolchain").read_text().strip() != "leanprover/lean4:v4.33.1":
        raise ValueError("the certificate uses Lean 4.33.1")
    for path, expected in PINS.items():
        if digest(project / path) != expected:
            raise ValueError("project source mismatch: " + path)
    source = prepared / "lean"
    imports = {}
    pattern = re.compile(r"^(?:(?:private|public) )?import ([A-Za-z0-9._]+)\s*$", re.M)
    for row in args.manifest.read_text().splitlines():
        name, expected, _ = row.split("\t")
        contents = (source / (name + ".lean")).read_bytes()
        if hashlib.sha256(contents).hexdigest() != expected or name in imports:
            raise ValueError("source mismatch or duplicate: " + name)
        imports[name] = set(pattern.findall(contents.decode()))
    if args.target not in imports:
        parser.error("unknown target")
    graph_data = {}

    def select(name):
        if name not in graph_data:
            graph_data[name] = imports[name] & imports.keys()
            for child in graph_data[name]:
                select(child)

    select(args.target)
    build = Path(tempfile.mkdtemp(prefix="kernel-", dir=prepared))
    print("Writing fresh objects and replay logs to", build, flush=True)
    clean_env = os.environ.copy()
    clean_env.pop("LEAN_PATH", None)
    inherited = subprocess.check_output(["lake", "env", "printenv", "LEAN_PATH"],
                                        cwd=project, env=clean_env, text=True).strip()
    lean = subprocess.check_output(["lake", "env", "which", "lean"],
                                   cwd=project, env=clean_env, text=True).strip()
    env = {**clean_env, "LEAN_PATH": str(build) + os.pathsep + inherited}

    def check(name):
        log = build / (name + ".log")
        with log.open("w") as out:
            subprocess.run([lean, "-j", "1", "-D", "Elab.async=false", "-M", str(args.memory_mb),
                            "-R", source, "-o", build / (name + ".olean"), source / (name + ".lean")],
                           cwd=project, env=env, stdout=out, stderr=subprocess.STDOUT, check=True)
            subprocess.run([lean, "-j", "1", ROOT / "replay_exact.lean"], cwd=project,
                           env={**env, "ERDOS142_REPLAY_MODULE": name}, stdout=out,
                           stderr=subprocess.STDOUT, check=True)
        report = log.read_text()
        if f"replaying {name}\n" not in report or any(
                marker in report for marker in ("sorryAx", "uses 'sorry'", "error:", "memory_exception")):
            raise ValueError("invalid compile or replay, see " + str(log))
        if name == MAIN:
            axioms = re.search(r"global_le_thirty_seven' depends on axioms:\s*\[([^]]+)\]", report)
            if axioms is None or set(axioms[1].replace("\n", " ").split(", ")) != {
                    "propext", "Classical.choice", "Quot.sound"}:
                raise ValueError("unexpected axiom report, see " + str(log))
        return name

    graph = TopologicalSorter(graph_data)
    graph.prepare()
    running, pending = set(), []
    checked = 0
    with ThreadPoolExecutor(max_workers=args.jobs) as pool:
        while graph.is_active():
            pending.extend(sorted(graph.get_ready()))
            while pending and len(running) < args.jobs:
                running.add(pool.submit(check, pending.pop(0)))
            finished, running = wait(running, return_when=FIRST_COMPLETED)
            for job in finished:
                name = job.result()
                graph.done(name)
                checked += 1
                print(f"{checked}/{len(graph_data)} {name}", flush=True)
    print(f"Compiled and replayed all {checked} modules for {args.target}.", flush=True)


if __name__ == "__main__":
    main()
