"""Reconstruct cyclic-window capacity induction from explained CNFs and LRAT proofs."""
from argparse import ArgumentParser, REMAINDER
import hashlib
import json
from pathlib import Path
import re
import subprocess
import tempfile

from explain_cnf import explain


def digest(path):
    h=hashlib.sha256()
    with path.open("rb") as f:
        while chunk:=f.read(2**20):h.update(chunk)
    return h.hexdigest()


def valid_witness(m,w,k,s):
    if s<0 or s>>w or s.bit_count()!=k:
        raise ValueError(f"invalid positive model at {w}")
    points={i for i in range(w) if (s>>i)&1}
    if any(all((a+j*d)%m in points for j in (1,2,3)) for a in points for d in range(1,m)):
        raise ValueError(f"cyclic four-term progression in witness at {w}")


def main():
    parser=ArgumentParser(description=__doc__)
    parser.add_argument("modulus",type=int)
    parser.add_argument("profile",type=Path)
    parser.add_argument("certs",type=Path)
    parser.add_argument("output",type=Path)
    parser.add_argument("--upto",required=True,type=int)
    parser.add_argument("--runner",nargs=REMAINDER,required=True,
                        help="command running CheckWindowCase.lean with the last three input paths appended")
    a=parser.parse_args()
    M=a.modulus
    rows=[tuple(map(int,l.split())) for l in a.profile.read_text().splitlines()[:a.upto]]
    if not 1<=a.upto<=M or len(rows)!=a.upto:raise ValueError("invalid requested width")
    caps=[0]
    evidence=[]
    with tempfile.TemporaryDirectory() as name:
        temp=Path(name)
        for w,k,s,_ in rows:
            if len(caps)!=w or k not in (caps[-1],caps[-1]+1):raise ValueError("invalid induction sequence")
            valid_witness(M,w,k,s)
            row=dict(width=w,cardinality=k,witness=str(s),refutations=[])
            if k==caps[-1]:
                part_path=a.certs/f"{w}.parts.json"
                if part_path.is_file():
                    book=json.loads(part_path.read_text())
                    selectors=book["selectors"]
                    if (book["width"]!=w or book["target"]!=k+1 or book["previous_capacities_sha256"]!=hashlib.sha256(bytes(caps)).hexdigest() or
                        len(set(selectors))!=len(selectors) or any(t<1 or t>w for t in selectors) or
                        [part["case"] for part in book["parts"]]!=list(range(1<<len(selectors)))):
                        raise ValueError("invalid cube cover")
                    cases=[(a.certs/f"width{w}"/str(part["case"]),[v if (part["case"]>>j)&1 else -v for j,v in enumerate(selectors)],part)
                           for part in book["parts"]]
                    row["selectors"]=selectors
                else:
                    cases=[(a.certs/str(w),[],{})]
                for prefix,cube,archived in cases:
                    cnf=prefix.with_suffix(".cnf")
                    lrat=prefix.with_suffix(".lrat")
                    expected=explain(M,w,caps,cnf,[],cube)
                    src=temp/"reasons.json"
                    src.write_text(json.dumps(expected,separators=(",",":"))+"\n")
                    result=subprocess.check_output([*a.runner,src,cnf.resolve(),lrat.resolve()],text=True)
                    found=re.search(r"Verified modulus (\d+), width (\d+), target (\d+), (\d+) explained clauses, (\d+) LRAT actions, (\d+) split assumptions and (\d+) excluded sets\.",result)
                    if not found:raise ValueError(result)
                    m,v,t,n,actions,splits,excluded=map(int,found.groups())
                    if (m,v,t,n,splits,excluded)!=(M,w,k+1,len(expected["reasons"]),len(cube),0):
                        raise ValueError("checker interpreted a different case")
                    cert=dict(units=cube,clauses=n,actions=actions,cnf_sha256=digest(cnf),
                              lrat_sha256=digest(lrat),explanations_sha256=digest(src))
                    if archived and any(archived[key]!=cert[key] for key in ("units","clauses","actions","cnf_sha256","lrat_sha256")):
                        raise ValueError("fresh mathematical replay and archived receipt differ")
                    row["refutations"].append(cert)
            evidence.append(row)
            caps.append(k)
            a.output.write_text(json.dumps(dict(modulus=M,verified_through=w,profile=evidence),indent=2)+"\n")
            print(f"Mathematical induction verified through width {w}, capacity {k}, {len(row['refutations'])} joint refutations.",flush=True)


if __name__=="__main__":main()
