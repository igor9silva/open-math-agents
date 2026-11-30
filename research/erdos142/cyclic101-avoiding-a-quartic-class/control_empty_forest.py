"""Test all three positive anchors and the failure modes of the forest reader."""
from argparse import ArgumentParser
from pathlib import Path
import struct
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent

def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument('--core-dir',type=Path,default=HERE)
    a = parser.parse_args()
    with tempfile.TemporaryDirectory(prefix='quartic101-control-') as name:
        work = Path(name)
        binary = work/'produce'
        subprocess.run(['c++','-O3','-std=c++17','-I',a.core_dir,
                        HERE/'produce_empty_forest.cpp','-o',binary],check=True)
        words = work/'words'
        words.write_text('10 1023\n11 2047\n12 11263\n13 44031\n14 175103\n15 1829327\n10 2253717\n10 1141929\n')
        check = ['lean','-j','1','--run',HERE/'CheckEmptyQuartic101.lean']
        samples = []
        for j in range(3):
            sample = work/f'sample-{j}'
            subprocess.run([binary,str(j),'0','1',words,sample],check=True)
            test = subprocess.run([*check,'--part',str(j),sample],text=True,capture_output=True,check=True)
            expected = f'anchor {j}: accepted 8 words, {[762,460,270][j]} leaves'
            if expected not in test.stdout: raise ValueError('unexpected positive control: '+test.stdout)
            print(expected,flush=True)
            samples.append(sample)
        data = samples[0].read_bytes()
        magic,word,n,mode,c = struct.unpack_from('<5I',data)
        assert magic == 0x31435041 and word == 1023 and mode == 1
        begin = 20 + 2*n - 1
        end = begin + (c+1)*16*n
        assert end < len(data) and any(data[begin:end])
        bad = work/'bad-sheet'
        bad.write_bytes(data[:begin] + bytes(end-begin))
        for argv, message in [
            (['--part','0',bad], 'invalid certificate for anchor 0, word 1023'),
            (['--part','0',samples[0],samples[0]], 'duplicate word 1023'),
            (['--all',*samples], 'missing required words for anchor 0')]:
            test = subprocess.run([*check,*argv],text=True,capture_output=True)
            if test.returncode == 0 or message not in test.stdout + test.stderr:
                raise RuntimeError(f'expected {message}, got {test.stdout} {test.stderr}')
            print('Rejected: '+message,flush=True)

if __name__ == '__main__':
    main()

