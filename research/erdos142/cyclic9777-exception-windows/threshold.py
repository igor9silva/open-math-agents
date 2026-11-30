"""Bisect the window length for a specified number of outside sites."""
import argparse
import json
from pathlib import Path
import subprocess

from two_outsiders import constraints, read_tsv, scan


def run(executable, output, count, lower, upper):
    output.mkdir(exist_ok=True, parents=True)
    while lower+1 < upper:
        width = (lower+upper)//2
        tsv = output/f"placements-{width}.tsv"
        result = subprocess.run([str(executable),str(width),str(tsv),"2000000"],
                                text=True,capture_output=True,check=True)
        if "Candidate limit" in result.stdout or "Coset 5," not in result.stdout:
            raise ValueError("the single-site enumeration was incomplete")
        report, witness = scan(width, read_tsv(tsv,width), count)
        print(json.dumps(report), flush=True)
        (output/f"audit-{count}-{width}.json").write_text(json.dumps(report,indent=2)+"\n")
        if witness is None:
            lower = width
        else:
            upper = witness["width"]
            (output/f"witness-{count}-{upper}.json").write_text(json.dumps(witness,separators=(",",":"))+"\n")
        constraints.cache_clear()
    print("first feasible width",upper,"last excluded",lower,flush=True)


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("generator",type=Path)
    cli.add_argument("output",type=Path)
    cli.add_argument("count",type=int)
    cli.add_argument("excluded_width",type=int)
    cli.add_argument("verified_upper_width",type=int)
    args = cli.parse_args()
    run(args.generator.resolve(),args.output,args.count,args.excluded_width,args.verified_upper_width)
