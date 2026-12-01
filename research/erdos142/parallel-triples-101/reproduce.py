"""Reproduce the cyclic and interval classifications and compare with the released data."""
import argparse
from hashlib import sha256
from pathlib import Path
import subprocess
import sys
import tempfile

ROOT=Path(__file__).resolve().parent


def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("output",type=Path,help="parent for a new verification directory")
    args=p.parse_args()
    args.output.mkdir(parents=True,exist_ok=True)
    work=Path(tempfile.mkdtemp(prefix="census-",dir=args.output.resolve()))
    print("New working directory:",work,flush=True)
    data=ROOT/"data"
    def run(cmd,target,err=None):
        with (work/target).open("w") as out:
            if err:
                with (work/err).open("w") as log:
                    subprocess.run(cmd,stdout=out,stderr=log,check=True)
            else:
                subprocess.run(cmd,stdout=out,check=True)
    def match(actual,expected=None):
        provided=data/(expected or actual)
        if (work/actual).read_bytes()!=provided.read_bytes():
            raise ValueError(f"{actual} differs from {provided.name}")
    for name in ("enumerate","incidence","complete","intervals"):
        subprocess.run(["c++","-O3","-std=c++17",ROOT/(name+".cpp"),"-o",work/name],check=True)
    run([work/"enumerate",work/"rooted.txt"],"counts.txt")
    match("counts.txt")
    run([work/"incidence",work/"unrooted.txt"],"incidence.txt")
    match("incidence.txt")
    for name in ("rooted.txt","unrooted.txt"):
        match(name,"catalogue.txt")
    print("Two searches reproduce the same 5,889 translation representatives. SHA-256",
          sha256((work/"rooted.txt").read_bytes()).hexdigest(),flush=True)
    run([work/"complete",work/"rooted.txt"],"completion-counts.txt","completion.log")
    match("completion-counts.txt")
    run([sys.executable,ROOT/"audit.py",work/"unrooted.txt",work/"completion-counts.txt"],"audit.txt")
    match("audit.txt")
    run([work/"intervals"],"intervals.txt","interval-nodes.txt")
    match("intervals.txt")
    run([sys.executable,ROOT/"interval_audit.py"],"interval-audit.txt")
    match("interval-audit.txt")
    run([sys.executable,ROOT/"windows.py",work/"unrooted.txt"],"windows.txt")
    match("windows.txt")
    print("Both extension tables, interval searches, saturation tests and minimum cyclic windows matched.")


if __name__=="__main__":
    main()
