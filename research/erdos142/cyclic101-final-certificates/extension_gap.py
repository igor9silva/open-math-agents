"""Find exactly when a maximum window configuration can extend to a cyclic 31-set."""
from argparse import ArgumentParser
import json
from pathlib import Path
import re
from window_audit import read_models,sites


def calculate(root):
    M=101
    full=(1<<M)-1
    caps=json.loads((root/"resultados.json").read_text())
    restricted=[0]*(M+1)
    first=[M+1]*32
    first[0]=0
    count=0
    # Look at each actual labelled 31-set, in absolute coordinates. Its kth
    # ordered point determines the first prefix supporting k points.
    for model in read_models(root/"Representantes101.lean"):
        pts=sites(model)
        for u in range(1,M):
            word=sum(1<<((u*x)%M) for x in pts)
            for _ in range(M):
                count+=1
                w=word
                for k in range(1,32):
                    lowest=w&-w
                    first[k]=min(first[k],lowest.bit_length())
                    w-=lowest
                word=((word<<1)&full)|(word>>(M-1))
    if count!=161600 or first[1:]!=caps["inside_a_model_first_width"]:
        raise ValueError("the absolute-coordinate sweep and cyclic gap method disagree")
    for w in range(M+1):restricted[w]=sum(t<=w for t in first[1:])
    source=(root/"Perfil101.lean").read_text()
    m=re.search(r'def occupancy \(t : Fin 102\) : ℕ :=\s*\[([^\]]+)\]',source)
    if not m or list(map(int,m[1].split(",")))!=restricted:
        raise ValueError("known-family prefix bounds differ from the earlier Lean table")
    gap=[a-b for a,b in zip(caps["window_capacity"],restricted)]
    if not all(g>=0 for g in gap):raise ValueError("the restricted maximum exceeds the unrestricted one")
    return dict(modulus=M,affine_images=count,extendible_capacity=restricted,
                unrestricted_capacity=caps["window_capacity"],gap=gap,
                counts_by_gap={str(z):gap.count(z) for z in sorted(set(gap))},
                largest_gap=max(gap),widths_at_largest_gap=[i for i,v in enumerate(gap) if v==max(gap)],
                widths_with_an_extendible_optimum=[i for i,v in enumerate(gap) if v==0])


def main():
    parser=ArgumentParser(description=__doc__)
    parser.add_argument("--directory",type=Path,default=Path(__file__).resolve().parent/"windows")
    parser.add_argument("--write",action="store_true")
    args=parser.parse_args()
    result=calculate(args.directory)
    target=args.directory/"extension-gap.json"
    if args.write:target.write_text(json.dumps(result,indent=2)+"\n")
    elif json.loads(target.read_text())!=result:raise ValueError("window deficit mismatch")
    print("Gap histogram",result["counts_by_gap"],"largest gap at",result["widths_at_largest_gap"])


if __name__=="__main__":main()
