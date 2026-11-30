"""Recompute the three exclusions and check a feasible instance at each next width."""
import argparse
from collections import Counter
import json
from pathlib import Path
import subprocess
import tempfile

from check_raw_edges import audit, clauses_for, initial_domains, possible
from two_outsiders import constraints, read_tsv, scan
from verify_exception_width import possibilities
from verify_witnesses import check

HERE = Path(__file__).resolve().parent
TARGETS = {2: (7744, 7126, 1524), 3: (7882, 21806, 3732), 4: (8016, 60012, 77252)}


def main():
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("--count", type=int, action="append", choices=TARGETS)
    cli.add_argument("--cpp", type=Path, help="also compare the independent C++ placement list")
    args = cli.parse_args()
    models = json.loads((HERE/"witnesses.json").read_text())
    for count in args.count or TARGETS:
        w, expected_singles, expected_tuples = TARGETS[count]
        row = next(r for r in models if r["width"] == w)
        check(row)
        rs, clauses = clauses_for(row["coset"],tuple(sorted(row["extra"])))
        if not possible(initial_domains(rs,row["start"],w),clauses,Counter()):
            raise ValueError("the direct decision procedure rejected a known witness")
        rows = possibilities(w-1)
        if len(rows) != expected_singles:
            raise ValueError("unexpected number of possible single placements")
        if args.cpp:
            with tempfile.TemporaryDirectory() as tmp:
                table = Path(tmp)/"candidates.tsv"
                result = subprocess.run([str(args.cpp.resolve()),str(w-1),str(table),"2000000"],
                                        text=True,capture_output=True,check=True)
                if ("Candidate limit" in result.stdout or "Coset 5," not in result.stdout or
                        sorted(read_tsv(table,w-1)) != sorted(rows)):
                    raise ValueError("the two single-site computations disagree")
        report, witness = scan(w-1,rows,count)
        raw = audit(w-1,rows,count)
        if (witness is not None or report["status"]!="excluded"
                or report["counts"]["checked_tuples"]!=expected_tuples or raw["tuples"]!=expected_tuples):
            raise ValueError("incomplete exclusion")
        print(json.dumps({"outsiders":count,"minimum":w,"projected":report["counts"],"direct":raw}),
              flush=True)
        constraints.cache_clear()
        clauses_for.cache_clear()


if __name__ == "__main__":
    main()
