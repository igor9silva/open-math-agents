"""Shortest cyclic windows supporting eight or nine triples in some direction."""
import argparse
from pathlib import Path

N = 101


def windows(catalogue):
    best = {}
    for line in catalogue.read_text().splitlines():
        k,w = map(int,line.split())
        t = [i for i in range(N) if w >> i & 1]
        a = sorted({(x+j)%N for x in t for j in range(3)})
        for u in range(1,51):  # opposite multipliers give reflected windows of the same width
            image = sorted(u*x%N for x in a)
            gap,i = max((image[(i+1)%len(image)] + (N if i+1==len(image) else 0) - x, i)
                        for i,x in enumerate(image))
            width = N+1-gap
            if k not in best or width < best[k][0]:
                start = image[(i+1)%len(image)]
                best[k] = (width,u,sorted((x-start)%N for x in image))
    return best


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("catalogue",type=Path)
    for k,data in sorted(windows(p.parse_args().catalogue).items()):
        print(k,*data)
