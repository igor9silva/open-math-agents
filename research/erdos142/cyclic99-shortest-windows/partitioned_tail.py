"""Replay the remaining plateau exclusions, one disjoint Boolean case at a time."""
from argparse import ArgumentParser
from hashlib import sha256
import json
from pathlib import Path
import re
import subprocess

from verify_profile import digest, instance, verify_witness


def main():
    p=ArgumentParser(description=__doc__)
    p.add_argument('profile',type=Path)
    p.add_argument('directory',type=Path)
    p.add_argument('--solver',required=True,type=Path)
    p.add_argument('--lean',required=True,type=Path)
    p.add_argument('--checker',required=True,type=Path)
    p.add_argument('--from-width',type=int,default=63)
    p.add_argument('--through',type=int,default=66)
    a=p.parse_args()
    rows=[tuple(map(int,l.split())) for l in a.profile.read_text().splitlines()]
    if not 2<=a.from_width<=a.through<=len(rows):
        raise ValueError('incomplete input profile')
    for w,k,word,_ in rows[:a.through]:
        verify_witness(99,w,k,word)
    caps=[0]+[r[1] for r in rows]
    for w in range(a.from_width,a.through+1):
        if caps[w]==caps[w-1]+1:
            print(w,'established by its witness and preceding capacity',flush=True)
            continue
        if caps[w]!=caps[w-1]:raise ValueError('invalid capacity step')
        # These are 1-based selector variables for the corresponding sites.
        selectors=[3,6,9,13]
        if max(selectors)>=w:raise ValueError('selectors must be interior sites')
        f=instance(99,w,caps[:w])
        initial=f.clauses.copy()
        folder=a.directory/f'width{w}'
        folder.mkdir(parents=True,exist_ok=True)
        parts=[]
        for case in range(1<<len(selectors)):
            units=[x if case>>j&1 else -x for j,x in enumerate(selectors)]
            f.clauses=initial+[(x,) for x in units]
            cnf=folder/f'{case}.cnf'
            proof=folder/f'{case}.lrat'
            receipt=folder/f'{case}.json'
            f.output(cnf)
            stamp=json.loads(receipt.read_text()) if receipt.exists() else {}
            code=digest(cnf)
            if stamp.get('cnf_sha256')!=code or not proof.exists() or stamp.get('lrat_sha256')!=digest(proof):
                if () in f.clauses:
                    empty=f.clauses.index(())+1
                    proof.write_text(f'{len(f.clauses)+1} 0 {empty} 0\n')
                else:
                    sat=subprocess.run([a.solver,'-q','--lrat',cnf,proof],text=True,stdout=subprocess.PIPE)
                    if sat.returncode!=20:raise ValueError(f'no refutation at width {w}, case {case}')
                check=subprocess.run([a.lean,'--run',a.checker,cnf,proof],text=True,stdout=subprocess.PIPE,check=True)
                r=re.search(r'LRAT checker accepted (\d+) actions for (\d+) clauses\.',check.stdout)
                if not r:raise ValueError('missing proof replay')
                stamp=dict(case=case,units=units,cnf_sha256=code,lrat_sha256=digest(proof),
                           actions=int(r[1]),clauses=int(r[2]))
                receipt.write_text(json.dumps(stamp)+'\n')
            parts.append(stamp)
            print(w,case,stamp['actions'],stamp['clauses'],flush=True)
        summary=dict(width=w,target=caps[w-1]+1,selectors=selectors,parts=parts,
                     previous_capacities_sha256=sha256(bytes(caps[:w])).hexdigest())
        (a.directory/f'{w}.parts.json').write_text(json.dumps(summary,indent=2)+'\n')
        print('Accepted all',len(parts),'assignments at width',w,flush=True)


if __name__=='__main__':main()
