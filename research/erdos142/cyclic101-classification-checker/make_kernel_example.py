"""Extract one checked search root as ordinary Lean literals and affine witnesses."""
from pathlib import Path
from struct import unpack_from
import argparse

# Published order of Erdos142Classes.representative. Each witness obtained with
# this lookup is checked against the actual Lean definition by correctTag.
REPRESENTATIVES = (
    45600453371974824420743,45600480393572588643719,48003571451185970553667,
    315321466712901527016657,315321467836602410603729,315321467838797138891985,
    530178056180120394023351,615863243307656581595975,615863531538032733274951,
    653642175029876254950215,653642175205797041128263,755678803227285964309783,
    1021090272117862775742535,1385453130961608346479685,1630430616197750168229635,
    1630430616198857967802115,
)
FIELD=(1<<101)-1


def locate(words):
    matches={}
    for i,base in enumerate(REPRESENTATIVES):
        points=[x for x in range(101) if base>>x&1]
        for u in range(1,101):
            bits=sum(1<<(u*x%101) for x in points)
            for v in range(101):
                if bits in words:
                    if bits in matches:raise ValueError('repeated affine model')
                    matches[bits]=(i,u,v)
                bits=(bits<<1 & FIELD) | (bits>>100)
    if set(matches)!=words:raise ValueError('unknown model')
    return matches


def records(data):
    offset=0
    while offset<len(data):
        magic,w,n,scope,col_count=unpack_from('<5I',data,offset)
        if magic!=0x31435041 or not 1<=n<=2000000 or scope>2 or col_count>6:raise ValueError('invalid header')
        offset+=20
        tree=data[offset:offset+2*n-1]; offset+=len(tree)
        size=16*n
        ncols=1+(scope==0)+col_count
        if offset+size*ncols>len(data):raise ValueError('truncated sheets')
        columns=[int.from_bytes(data[offset+i*size:offset+(i+1)*size], 'little') for i in range(ncols)]
        offset+=size*ncols
        rows=[b for b in tree if b>=254]
        if len(rows)!=n:raise ValueError('wrong row count')
        all_field=((1<<(128*n))-1)//((1<<128)-1)*FIELD
        mode=columns.pop(0) if not scope else (all_field if scope==1 else 0)
        can=columns.pop(0)
        tags=[]
        for j,b in enumerate(rows):
            if b==254:
                word=(can>>(128*j))&((1<<128)-1)
                tags.append((j,word));can&=~(FIELD<<(128*j))
        yield w,tree,mode,can&mode,can&~mode,columns,tags


def word_lit(value):return f'(certWord% "{value:x}")'


def main():
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument('binary',type=Path);ap.add_argument('word',type=int);ap.add_argument('output',type=Path)
    args=ap.parse_args()
    matches=[r for r in records(args.binary.read_bytes()) if r[0]==args.word]
    if len(matches)!=1:raise ValueError('root missing or repeated')
    w,tree,mode,wide,narrow,planes,tags=matches[0]
    hit=locate({v for _,v in tags})
    flat_tree=tree.replace(bytes([254]),bytes([255])).hex()
    tag_terms=[]
    for j,v in tags:
        i,u,b=hit[v];tag_terms.append(f'⟨{j},{v},{i},{u},{b}⟩')
    ns=f'Erdos142Root{w}'
    lines=['import LivroDeClassificacao101','import LiteraisDeCertificados101','',f'namespace {ns}',
           'open Erdos142Packed Erdos142ClassifiedForest Erdos142QuarterForest Erdos142QuarterAtlas',
           'open Finset Erdos142Reduction Erdos142DenseHalves Erdos142ClassOrbits',
           'set_option maxRecDepth 250000','set_option maxHeartbeats 0',
           'set_option exponentiation.threshold 3500000',f'private def f : Forest := .root {w} (certTree% "{flat_tree}")',
           'private def mode : ℕ := '+word_lit(mode),
           'private def planes : List ℕ := ['+', '.join(map(word_lit,planes))+']',
           'private def wide : Sheet := ⟨'+word_lit(wide)+',planes⟩',
           'private def narrow : Sheet := ⟨'+word_lit(narrow)+',planes⟩',
           'private def tags : List Tag := ['+', '.join(tag_terms)+']',
           'private theorem checked : accepts (forestLayout f) mode wide narrow tags 30 17=true := by decide +kernel',
           'theorem in_family (A : Finset G) (safe : Free A) (large : 31≤A.card)',
           f'    (dense : 18≤(half∩A).card) (root : quarterWord A={w}) : A∈family univ := by',
           '  have inTree : f.Has (quarterWord A) := root',
           '  rcases accepts_sound checked A safe inTree with small|sparse|good',
           '  · omega','  · omega','  · exact good', '#print axioms in_family',f'end {ns}']
    args.output.write_text('\n'.join(lines)+'\n')


if __name__=='__main__':main()
