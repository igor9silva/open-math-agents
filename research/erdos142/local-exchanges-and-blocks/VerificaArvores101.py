"""Replay the two small symmetry certificates using ordinary Python sets.

Run python3 VerificaArvores101.py in the folder with the two Lean data files.
Every failed branch is justified by an original four-term progression or
by counting the actual available offsets. This script shares no Lean code.
"""
from collections import Counter
from pathlib import Path
import re

ROOT = Path(__file__).resolve().parent


def decode_block(value):
    tag, rest = value % 65536, value // 65536
    if tag == 0:
        return None, rest
    if tag <= 50:
        present, rest = decode_block(rest)
        absent, rest = decode_block(rest)
        return ('split', tag, present, absent), rest
    return ('hit', *divmod(tag - 51, 101)), rest


def load_tree(name, parts, entry, typename):
    text = (ROOT / name).read_text()
    definitions = {}
    tokens = re.compile(r'0x[\da-f]+|' + parts + r'\d+|\.small|\.hit|\.split|block|\d+|[()]')

    def parse(expression):
        words = iter(tokens.findall(expression))

        def take(word):
            if word == '(':
                result = take(next(words))
                if next(words) != ')':
                    raise ValueError('Unbalanced term')
                return result
            if word == '.small':
                return None
            if word == '.hit':
                return ('hit', int(next(words)), int(next(words)))
            if word == '.split':
                i = int(next(words))
                return ('split', i, take(next(words)), take(next(words)))
            if word == 'block':
                tree, tail = decode_block(int(next(words), 16))
                if tail != 0:
                    raise ValueError('Unused instructions in compressed block')
                return tree
            return definitions[word]

        tree = take(next(words))
        if next(words, None) is not None:
            raise ValueError('Trailing expression')
        return tree

    pattern = r'^(?:private )?def (' + parts + r'\d+|' + entry + r') : ' + typename + r' :=\s*(.+)$'
    for found in re.finditer(pattern, text, re.MULTILINE):
        definitions[found[1]] = parse(found[2])
    return definitions[entry]


def audit(tree, required, allowed, limit, coordinate, centre):
    counts = Counter()

    def visit(node, needed, possible):
        if node is None:
            counts['small'] += 1
            if len(possible) > limit:
                raise ValueError('Invalid cardinality leaf')
        elif node[0] == 'hit':
            counts['progression'] += 1
            _, start, step = node
            if not 0 < step < 101:
                raise ValueError('Invalid step')
            for j in range(4):
                x = (start + j*step) % 101
                if x == 0 and centre:
                    continue
                if x == 0 or coordinate(x) not in needed:
                    raise ValueError(f'Missing marked site {x}')
        else:
            counts['split'] += 1
            _, i, yes, no = node
            if i not in possible or i in needed:
                raise ValueError('Repeated or unknown split index')
            visit(yes, needed | {i}, possible)
            visit(no, needed, possible - {i})

    visit(tree, required, allowed)
    print('splits', counts['split'], 'progression leaves', counts['progression'],
          'cardinality leaves', counts['small'])


if __name__ == '__main__':
    fifths = load_tree('CertificadoQuintas.lean', 'branch', 'orbitCertificate', 'Cover')
    logs = {pow(2, k, 101): k % 20 for k in range(100)}
    if len(logs) != 100:
        raise ValueError('Incomplete orbit table')
    print('Order-five symmetry')
    audit(fifths, set(), set(range(20)), 5, logs.__getitem__, False)
    mirror = load_tree('CertificadoReflexao.lean', 'part', 'certificate', 'Tree')
    print('Reflection with zero and an anchored opposite pair')
    audit(mirror, {1}, set(range(1, 51)), 14, lambda x: min(x, 101-x), True)
