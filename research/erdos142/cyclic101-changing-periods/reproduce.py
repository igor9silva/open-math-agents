"""Rebuild both digit searches, the independent repairs and their pointwise audit."""
import argparse
from pathlib import Path
import os
import subprocess
import sys
import tempfile


ROOT=Path(__file__).resolve().parent


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--short',action='store_true',
                        help='reproduce the exchange profile through six losses')
    args=parser.parse_args()
    with tempfile.TemporaryDirectory(prefix='erdos142-cuts-') as name:
        work=Path(name)
        def verify(command,record,input_file=None):
            with (ROOT/input_file if input_file else Path(os.devnull)).open('rb') as stream:
                body=subprocess.check_output(command,stdin=stream,stderr=subprocess.DEVNULL)
            saved=(ROOT/record).read_bytes()
            if record=='reparos-cpp.txt' and args.short:
                saved=b''.join(saved.splitlines(keepends=True)[:7])
            if body!=saved:
                raise ValueError(f'computed output differs from {record}')
            print('Reproduced',record,flush=True)
        for stem in ('cut_survey','count_dual','repair99'):
            subprocess.run([os.environ.get('CXX','c++'),'-O3','-std=c++17',
                            ROOT/(stem+'.cpp'),'-o',work/stem],check=True)
        verify([work/'cut_survey','3'],'tres.txt','parents.txt')
        for f,k,target in [(0,28,'independentes-31.txt'),(1,27,'independentes-30.txt'),
                           (2,27,'independentes-restauraveis.txt')]:
            verify([work/'count_dual',str(f),str(k)],target,'parents.txt')
        verify([work/'repair99','0','6' if args.short else '8'],'reparos-cpp.txt')
        for lo,hi,filename in [(0,4,'reparos-99.json'),(5,6,'reparos-99-perdas-5-6.json')]:
            dest=work/filename
            subprocess.run([sys.executable,ROOT/'repair99.py',str(hi),dest,'--first-loss',str(lo)],check=True)
            if dest.read_bytes()!=(ROOT/filename).read_bytes():
                raise ValueError('independent exact repair count differs')
        subprocess.run([sys.executable,ROOT/'audit_dual.py'],check=True)


if __name__=='__main__':main()
