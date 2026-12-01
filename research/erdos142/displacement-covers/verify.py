#!/usr/bin/env python3
"""Compile and independently replay every manuscript module in a fresh directory."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parent
BASIC = 'FormalConjecturesForMathlib/Combinatorics/AP/Basic.lean'
AP_HASH = '62f0a0987d49c5dbfd7b4f82a4f3dd4faba7ad545c676df06d0cda009567b5c3'
MATHLIB = '0df444a360eaa60ab8c11dca51a86af692955474'
MODULES = ('TwoRows', 'UnitTripleComparison', 'VariableBlocks', 'FrequentPatterns',
           'FixedDisplacements', 'DifferenceBasis', 'ResidueTiles', 'LinearHost',
           'DisplacementFrequency', 'SparseHost', 'PerfectLift', 'SparseConsequences',
           'SmallCover', 'SmallWidthSearch', 'SmallWidthSharp', 'StepMenus',
           'SingerCounting', 'SingerGeometry', 'SingerDifferenceSet', 'OptimalHost',
           'MenuMarks', 'MenuTable', 'MinimalMenus', 'MenuPairs', 'GeneralTiles',
           'FinitePacking', 'MenuScales', 'GeneralMenu', 'AllMenus', 'PackingLower',
           'FailedMenus', 'FailureCount')


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument('project', type=Path, help='built formal-conjectures checkout with the documented pins')
    p.add_argument('output', type=Path, help='parent directory for a fresh build')
    args = p.parse_args()
    project = args.project.resolve()
    if (project/'lean-toolchain').read_text().strip() != (ROOT/'lean-toolchain').read_text().strip():
        raise ValueError('This manuscript uses Lean 4.33.1')
    packages = json.loads((project/'lake-manifest.json').read_text())['packages']
    if next(p['rev'] for p in packages if p['name']=='mathlib') != MATHLIB or digest(project/BASIC) != AP_HASH:
        raise ValueError('Mathlib or the extremal-function definition differs from the paper')
    args.output.mkdir(parents=True, exist_ok=True)
    build = Path(tempfile.mkdtemp(dir=args.output.resolve(), prefix='kernel-'))
    leanpath = subprocess.check_output(['lake', 'env', 'printenv', 'LEAN_PATH'], cwd=project, text=True).strip()
    env = {**os.environ, 'LEAN_PATH': os.pathsep.join((str(build), leanpath))}
    version = subprocess.check_output(['lean','--version'],cwd=project,env=env,text=True).strip()
    if 'version 4.33.1' not in version:
        raise ValueError(version)
    rows = []
    print('Build directory:', build, flush=True)
    for name in MODULES:
        source = ROOT/(name+'.lean')
        log = build/(name+'.log')
        with log.open('w') as stream:
            subprocess.run(['lean','-j','1','-D','Elab.async=false','-M','9000','-R',str(ROOT),
                            '-o',str(build/(name+'.olean')),str(source)],
                           cwd=project,env=env,stdout=stream,stderr=subprocess.STDOUT,check=True)
            subprocess.run(['lean','-j','1',str(ROOT/'ReplayModule.lean')],cwd=project,
                           env={**env,'ERDOS142_REPLAY_MODULE':name},stdout=stream,stderr=subprocess.STDOUT,check=True)
        checked = log.read_text()
        if 'replaying '+name+'\n' not in checked or any(t in checked for t in ('error:', 'sorryAx','ofReduceBool','memory_exception')):
            raise RuntimeError(f'Unexpected verification report in {log}')
        rows.append(name+'\t'+digest(source))
        print('Replayed',name,flush=True)
    (build/'verified-sources.tsv').write_text('\n'.join(rows)+'\n')
    print(f'Replayed all {len(rows)} modules.',flush=True)


if __name__ == '__main__':
    main()
