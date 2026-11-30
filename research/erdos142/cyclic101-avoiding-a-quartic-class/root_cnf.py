"""Prepare an anchored negative example and a nearby satisfiable control."""
from argparse import ArgumentParser
from pathlib import Path
from encode import Encoding, EDGES, GROUPS, H

ROOT = 2253717


def build(counts):
    yes = {0} | {x for i,x in enumerate(H) if ROOT>>i&1}
    no = set(GROUPS[3]) | (set(H)-yes)
    form = Encoding()
    form.clauses.extend([v+1] for v in sorted(yes))
    form.clauses.extend([-(v+1)] for v in sorted(no))
    for edge in EDGES:
        if not no.intersection(edge):
            form.clauses.append([-(x+1) for x in edge if x not in yes])
    for k,group in zip(counts, GROUPS[1:3], strict=True):
        form.exact([v+1 for v in group],k)
    return f'p cnf {form.variables} {len(form.clauses)}\n'+''.join(
        ' '.join(map(str,clause))+' 0\n' for clause in form.clauses)


if __name__=='__main__':
    parser=ArgumentParser(description=__doc__)
    parser.add_argument('negative',type=Path)
    parser.add_argument('positive',type=Path)
    args=parser.parse_args()
    args.negative.write_text(build((10,10)))
    args.positive.write_text(build((7,12)))
