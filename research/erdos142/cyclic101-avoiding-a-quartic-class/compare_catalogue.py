"""Compare all 97,741 C++ starting words with the previously certified Lean bitmap."""
from argparse import ArgumentParser
from hashlib import sha256
import json
from pathlib import Path
import re


def main():
    cli=ArgumentParser(description=__doc__)
    cli.add_argument('words',type=Path)
    cli.add_argument('lean_table',type=Path)
    args=cli.parse_args()
    record=json.loads(Path(__file__).with_name('catalogue-comparison.json').read_text())
    raw=args.lean_table.read_bytes()
    if sha256(raw).hexdigest()!=record['formal_table_sha256']:raise ValueError('wrong Lean source')
    text=raw.decode().split('def bitmap12P0')[0]
    pages={}
    for n,inner in re.findall(r'def bitmap10P(\d+) : ℕ := packBlocks \[(.*?)\]',text,re.S):
        blocks=[int(item.strip(),0) for item in inner.split(',') if item.strip()]
        if any(x<0 or x>=2**1024 for x in blocks):raise ValueError('oversize block')
        pages[int(n)]=sum(x<<(1024*i) for i,x in enumerate(blocks))
    mapping=re.findall(r'\| (\d+) => bitmap10P(\d+)',text)
    if any(i!=j for i,j in mapping) or {int(i) for i,_ in mapping}!=set(pages):
        raise ValueError('wrong page mapping')
    table=b''.join(pages.get(i,0).to_bytes(32768,'little') for i in range(128))
    expected=bytearray(2**22)
    nwords=0
    for line in args.words.read_text().splitlines():
        size,w=map(int,line.split())
        if w.bit_count()!=size or not 0<=w<2**25:raise ValueError('invalid word')
        if size>=10:
            offset,k=divmod(w,8)
            if expected[offset]>>k&1:raise ValueError('duplicate word')
            expected[offset]|=1<<k;nwords+=1
    if nwords!=record['root_count'] or table!=expected or sha256(table).hexdigest()!=record['bits_sha256']:
        raise ValueError('bitmap mismatch')
    print('All 128 pages agree with the certified bitmap;',nwords,'starting words.')


if __name__=='__main__':
    main()
