"""Pack the complete list of canonical quartic roots into 128 fixed-width pages."""
from argparse import ArgumentParser
from pathlib import Path
from hashlib import sha256


def main():
    parser=ArgumentParser(description=__doc__);parser.add_argument('list',type=Path);parser.add_argument('output',type=Path)
    args=parser.parse_args();bits=bytearray(2**22);count=nine=0
    for line in args.list.read_text().splitlines():
        size,word=map(int,line.split())
        if not 0<=word<2**25 or size!=word.bit_count():raise ValueError('invalid starting word')
        if size<9:continue
        byte,shift=divmod(word,8)
        if bits[byte]>>shift&1:raise ValueError('duplicate starting word')
        bits[byte]|=1<<shift;count+=1;nine+=size==9
    if (count,nine)!=(143926,46185):raise ValueError((count,nine))
    args.output.write_bytes(bits)
    print(f'{count} roots including {nine} of weight nine; SHA-256 {sha256(bits).hexdigest()}')


if __name__=='__main__':main()
