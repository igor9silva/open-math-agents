"""Reconstruct the CNF for the single published quartic root and replay its LRAT proof."""
from argparse import ArgumentParser
from hashlib import sha256
import json
from pathlib import Path
import subprocess
import tempfile

from sat_quartic import encode


def dimacs(path, known):
    variables, clauses = encode(238215, known)
    data = f'p cnf {variables} {len(clauses)}\n' + ''.join(' '.join(map(str,c))+' 0\n' for c in clauses)
    path.write_text(data)
    return sha256(data.encode()).hexdigest()


def main():
    parser=ArgumentParser(description=__doc__)
    parser.add_argument('--lean',default='lean',help='Lean executable from version 4.33.1')
    parser.add_argument('--cadical',help='also recover and independently check the unblocked SAT model')
    args=parser.parse_args(); here=Path(__file__).resolve().parent
    records=json.loads((here/'known-placements.json').read_text())['placements']
    receipt=json.loads((here/'sat-receipt.json').read_text()); proof=here/'quartic238215.lrat'
    if sha256(proof.read_bytes()).hexdigest()!=receipt['lrat_sha256']:raise ValueError('wrong proof digest')
    with tempfile.TemporaryDirectory() as tmp:
        cnf=Path(tmp)/'root.cnf'
        if dimacs(cnf,[r['points'] for r in records])!=receipt['blocked_sha256']:raise ValueError('changed encoding')
        cmd=[args.lean,'-j','1','--run',str(here/'CheckQuarticLRAT.lean'),str(cnf),str(proof)]
        subprocess.run(cmd,check=True)
        if dimacs(cnf,[])!=receipt['unblocked_sha256']:raise ValueError('changed control encoding')
        control=subprocess.run(cmd,capture_output=True,text=True)
        if control.returncode==0 or 'LRAT proof rejected' not in control.stdout+control.stderr:
            raise ValueError('proof must fail when the known placement is allowed')
        if args.cadical:
            output=subprocess.run([args.cadical,'-q',str(cnf)],capture_output=True,text=True)
            if output.returncode!=10:raise ValueError('satisfiable control failed')
            literals=[int(k) for line in output.stdout.splitlines() if line.startswith('v ') for k in line.split()[1:]]
            points={k-1 for k in literals if 1<=k<=101}
            expected=next(set(r['points']) for r in records if r['root']==238215)
            if points!=expected or len(points)!=31 or any(all((a+k*d)%101 in points for k in range(4))
                                                         for a in range(101) for d in range(1,101)):
                raise ValueError('incorrect positive model')
        print('Checked the archived refutation and the control with the known placement allowed.')


if __name__=='__main__':main()
