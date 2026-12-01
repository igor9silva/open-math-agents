"""Recheck the comparison against the Erdos problem's actual finite extremal function."""
import argparse
from hashlib import sha256
import json
import os
from pathlib import Path
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parent
NAME = "UnitTripleComparison"
BASIC = "FormalConjecturesForMathlib/Combinatorics/AP/Basic.lean"
BASIC_HASH = "62f0a0987d49c5dbfd7b4f82a4f3dd4faba7ad545c676df06d0cda009567b5c3"
MATHLIB = "0df444a360eaa60ab8c11dca51a86af692955474"

def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("project", type=Path, help="built formal-conjectures checkout")
    parser.add_argument("output", type=Path, help="directory for fresh verification runs")
    args = parser.parse_args()
    project = args.project.resolve()
    if (project / "lean-toolchain").read_text().strip() != "leanprover/lean4:v4.33.1":
        raise ValueError("the manuscript uses Lean 4.33.1")
    packages = json.loads((project / "lake-manifest.json").read_text())["packages"]
    if not any(pkg["name"] == "mathlib" and pkg.get("rev") == MATHLIB for pkg in packages):
        raise ValueError("Mathlib revision mismatch")
    if sha256((project / BASIC).read_bytes()).hexdigest() != BASIC_HASH:
        raise ValueError("the arithmetic progression definitions differ from the pinned source")
    args.output.mkdir(parents=True, exist_ok=True)
    obj = Path(tempfile.mkdtemp(prefix="comparison-", dir=args.output.resolve()))
    env = os.environ.copy()
    env.pop("LEAN_PATH", None)
    def lake(*command):
        return subprocess.check_output(["lake", "env", *command], cwd=project, env=env, text=True).strip()
    lean, paths = lake("which", "lean"), lake("printenv", "LEAN_PATH")
    env["LEAN_PATH"] = str(obj) + os.pathsep + paths
    env["ERDOS142_REPLAY_MODULE"] = NAME
    source = ROOT / (NAME + ".lean")
    log = obj / "verification.txt"
    with log.open("w") as stream:
        commands = ([lean, "-j", "1", "-D", "Elab.async=false", "-R", ROOT, "-o", obj / (NAME+".olean"), source],
                    [lean, "-j", "1", ROOT.parent / "ReplayModule.lean"])
        for command in commands:
            subprocess.run(command, cwd=project, env=env, stdout=stream, stderr=subprocess.STDOUT, check=True)
    report = log.read_text()
    expected = "'ParallelTriples.Comparison.interval_comparison' depends on axioms: [propext, Classical.choice, Quot.sound]"
    if expected not in report or "replaying "+NAME+"\n" not in report or any(s in report for s in ("error:", "sorryAx", "ofReduceBool")):
        raise ValueError("incomplete replay: "+str(log))
    print("Source SHA-256:", sha256(source.read_bytes()).hexdigest())
    print(report, end="")

if __name__ == "__main__":
    main()
