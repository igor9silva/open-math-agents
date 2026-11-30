"""Reconcile cyclic window capacities, tight configurations and distances to the sixteen orbits."""
import argparse
import json
from pathlib import Path
import re


P = 101
FIELD = (1 << P) - 1
CYCLIC_COEFFICIENTS = (1 << (6 * P)) - 1


def sites(mask):
    return [i for i in range(P) if mask >> i & 1]


def check_free(mask, n, k):
    if mask < 0 or mask >> n or mask.bit_count() != k:
        raise ValueError("invalid width or size of witness")
    for d in range(1,P):
        hits = mask
        for j in (1,2,3):
            shift = j*d % P
            hits &= ((mask << shift) & FIELD) | (mask >> (P-shift))
        if hits:
            raise ValueError("cyclic progression in witness")


def distances(target, source):
    xs = sites(source)
    target_coeff = sum(1 << (6*x) for x in sites(target))
    best = -1
    attaining = []
    for u in range(1,P):
        product = [(u*x)%P for x in xs]
        scaled = sum(1 << x for x in product)
        reflected_coeff = sum(1 << (6*((-x)%P)) for x in product)
        convolution = target_coeff*reflected_coeff % CYCLIC_COEFFICIENTS
        for v in range(P):
            placement = ((scaled << v) & FIELD) | (scaled >> (P-v))
            count = (placement & target).bit_count()
            if count != ((convolution >> (6*v)) & 63):
                raise ValueError("cyclic convolution disagrees with direct intersections")
            if count > best:
                best, attaining = count, []
            if count == best:
                attaining.append([u,v])
    return dict(maximum=best, maps=attaining)


def minimum_widths(models):
    overall = [P+1]*32
    complete = []
    for m in models:
        lowest = [P+1]*32
        for u in range(1,P):
            z = sorted((u*x)%P for x in sites(m))
            wrap = z+[x+P for x in z]
            for k in range(1,32):
                lowest[k] = min(lowest[k], min(wrap[i+k-1]-z[i]+1 for i in range(31)))
        complete.append(lowest[31])
        overall = list(map(min, overall, lowest))
    return complete, overall[1:]


def read_models(path):
    raw = re.search(r'def masks\s*:\s*List ℕ\s*:=\s*\[([^\]]+)\]',path.read_text())
    if not raw:
        raise ValueError("missing representative table")
    models = list(map(int,raw[1].split(",")))
    if len(set(models)) != 16:
        raise ValueError("expected sixteen distinct representatives")
    for m in models:
        check_free(m,P,31)
    return models


def analyse(root):
    models = read_models(root/"Representantes101.lean")
    widths, inside_width = minimum_widths(models)
    rows = [list(map(int,l.split())) for l in (root/"profile101.txt").read_text().splitlines()]
    caps = [0]
    for w,k,mask,_ in rows:
        if w != len(caps) or k not in (caps[-1],caps[-1]+1):
            raise ValueError("invalid consecutive capacity table")
        check_free(mask,w,k)
        caps.append(k)
    if len(caps)!=67 or caps[66]!=30 or min(widths)!=76:
        raise ValueError("insufficient data for the tail")
    caps += [30]*9 + [31]*26
    assert len(caps) == 102
    tight = {}
    first = {}
    for w in (58,62,66):
        lines = (root/f"optimal{w}.txt").read_text().splitlines()
        sets = [int(l.split()[1]) for l in lines if l.startswith("set ")]
        label,width,k,count,nodes = lines[-1].split()
        if label!="total" or (int(width),int(k),int(count))!=(w,caps[w],len(sets)):
            raise ValueError("inconsistent configuration census")
        if len(set(sets))!=len(sets) or len(sets)!=2 or caps[w-1]+1!=caps[w]:
            raise ValueError("invalid or duplicate tight sets")
        for word in sets:
            check_free(word,w,caps[w])
        if sum(1 << (w-1-x) for x in sites(sets[0])) != sets[1]:
            raise ValueError("the two normalized sets are not reflections")
        s=sets[0]
        comparisons=[distances(s,m) for m in models]
        top=max(x["maximum"] for x in comparisons)
        extensions=[]
        for x in range(P):
            if s>>x&1:
                continue
            try: check_free(s|(1<<x),P,caps[w]+1)
            except ValueError: continue
            extensions.append(x)
        tight[str(w)]=dict(card=caps[w], normalized=[str(z) for z in sets], nodes=int(nodes),
                           one_point_extensions=extensions, max_intersection=top,
                           removals_to_optimum=caps[w]-top, additions_to_optimum=31-top,
                           per_model=comparisons)
        first[w]=s
    pairs={f"{a}-{b}":distances(first[a],first[b]) for a,b in ((58,62),(58,66),(62,66))}
    return dict(modulus=P, window_capacity=caps, earliest_width=[caps.index(k) for k in range(32)],
                full_model_minimum_widths=widths, inside_a_model_first_width=inside_width,
                tight=tight, comparisons_between_tight_sets=pairs)


if __name__=="__main__":
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("directory",type=Path)
    parser.add_argument("output",type=Path)
    args=parser.parse_args()
    result=analyse(args.directory)
    args.output.write_text(json.dumps(result,indent=2)+"\n")
    for w,row in result["tight"].items():
        print(w,row["card"],row["max_intersection"],row["removals_to_optimum"],
              row["additions_to_optimum"],len(row["one_point_extensions"]))
