"""Reproduce the cyclic interval capacities and the tight-window enumerations."""
import argparse
import json
from math import gcd
import os
from pathlib import Path
import subprocess
import sys
import tempfile

from verify_profile import verify_witness


ROOT=Path(__file__).resolve().parent


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--upto',type=int)
    parser.add_argument('--lrat',action='store_true',help='also regenerate and replay logical certificates')
    parser.add_argument('--solver',type=Path)
    parser.add_argument('--lean',type=Path)
    parser.add_argument('--certificate-dir',type=Path)
    args=parser.parse_args()
    if args.lrat and not (args.solver and args.lean):
        parser.error('--lrat requires --solver and --lean')
    rows=[tuple(map(int,l.split())) for l in (ROOT/'widths.txt').read_text().splitlines()]
    upto=args.upto or rows[-1][0]
    if not 1<=upto<=len(rows):
        parser.error('choose a width covered by widths.txt')
    if upto>=62:
        source=[x for x in range(99) if rows[57][2]>>x&1]
        dst=rows[61][2]
        maps=[(sum(dst>>((u*x+v)%99)&1 for x in source),u,v)
              for u in range(1,99) if gcd(u,99)==1 for v in range(99)]
        peak=max(n for n,_,_ in maps)
        reached=[[u,v] for n,u,v in maps if n==peak]
        receipt=json.loads((ROOT/'evidence.json').read_text())['width58_to_width62']
        if (peak,reached,len(maps))!=(receipt['maximum_overlap'],receipt['attaining_affine_maps'],receipt['affine_maps_examined']):
            raise ValueError('incorrect affine overlap between the tight windows')
    with tempfile.TemporaryDirectory(prefix='period-99-width-') as name:
        work=Path(name)
        program=work/'width-profile'
        subprocess.run([os.environ.get('CXX','c++'),'-O3','-std=c++17',ROOT/'width_profile.cpp','-o',program],check=True)
        witnesses=work/'witnesses.txt'
        for w,k,s,_ in rows[:upto]:
            verify_witness(99,w,k,s)
        witnesses.write_text(''.join(f'{w} {s}\n' for w,k,s,n in rows[:upto]))
        data=subprocess.check_output([program,'99',str(upto),'--witnesses',witnesses],text=True)
        fresh=[tuple(map(int,l.split())) for l in data.splitlines()]
        if [r[:3] for r in fresh] != [r[:3] for r in rows[:upto]]:
            raise ValueError('capacity or verified witness differs')
        profile=work/'widths.txt'
        profile.write_text(data)
        print(f'Reproduced all window capacities through {upto}.',flush=True)
        for source in sorted(ROOT.glob('optimal*.txt')):
            width=int(source.stem.removeprefix('optimal'))
            if width>upto:continue
            expected=source.read_text()
            computed=subprocess.check_output([program,'99',str(width),'--count',profile],text=True)
            if computed!=expected:raise ValueError(f'normalized models differ at width {width}')
            receipt=work/f'shapes{width}.json'
            blocked=work/f'only{width}.cnf'
            subprocess.run([sys.executable,ROOT/'audit_optimal.py','99',profile,source,receipt,blocked],check=True)
            if receipt.read_bytes()!=(ROOT/receipt.name).read_bytes():
                raise ValueError(f'affine classification differs at width {width}')
        if args.lrat:
            dest=args.certificate_dir or work/'certificates'
            subprocess.run([sys.executable,ROOT/'verify_profile.py','99',profile,dest,'--upto',str(upto),
                            '--solver',args.solver.resolve(),'--lean',args.lean.resolve(),
                            '--checker',ROOT/'CheckWindowLRAT.lean'],check=True)
            for formula in sorted(work.glob('only*.cnf')):
                proof=dest/(formula.stem+'.lrat')
                sat=subprocess.run([args.solver.resolve(),'-q','--lrat',formula,proof])
                if sat.returncode!=20:raise ValueError('the listed models do not exhaust '+formula.stem)
                subprocess.run([args.lean.resolve(),'--run',ROOT/'CheckWindowLRAT.lean',formula,proof],check=True)


if __name__=='__main__':main()
