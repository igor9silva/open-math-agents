"""Compare all digit sets at once via their minimal forbidden subsets."""
from argparse import ArgumentParser


def support(start, step, length, modulus):
    mask = 0
    for index in range(length):
        mask |= 1 << ((start + index * step) % modulus)
    return mask


def minimal(masks):
    kept = []
    for mask in sorted(masks, key=int.bit_count):
        if all(old & mask != old for old in kept):
            kept.append(mask)
    return frozenset(kept)


def obstructions(length, modulus, height=None):
    uniform, crossing = set(), set()
    if height is None:
        for step in range(1, modulus):
            for start in range(modulus):
                mask = support(start, step, length, modulus)
                uniform.add(mask)
                wraps = (start + (length - 1) * step) // modulus
                if 0 < wraps < length - 1:
                    crossing.add(mask)
    else:
        width = height * modulus
        for step in range(1, (width - 1) // (length - 1) + 1):
            span = (length - 1) * step
            for start in range(min(modulus, width - span)):
                mask = support(start, step, length, modulus)
                uniform.add(mask)
                if start + span >= modulus:
                    crossing.add(mask)
    return minimal(uniform), minimal(crossing)


def predicted(length, modulus):
    if modulus == 1:
        return 1, 1
    prime = next(d for d in range(2, modulus + 1) if modulus % d == 0)
    if prime == modulus and length == modulus - 1 and modulus >= 5:
        height = 2
    elif length > modulus - modulus // prime:
        height = (length + prime - 1) // prime
    else:
        height = (length + 1) // 2
    return height, max(2, height) if length >= 3 else height


def check(modulus, every_height):
    cases = 0
    for length in range(2, 2 * modulus + 4):
        base = obstructions(length, modulus)
        least = predicted(length, modulus)
        heights = (range(1, length + 2) if every_height else
                   {1, 2, length - 1, length, *least, *(max(1, h - 1) for h in least)})
        for height in sorted(heights):
            finite = obstructions(length, modulus, height)
            for name, full, part, hmin in zip(('uniform', 'independent'), base, finite, least):
                if (full == part) != (hmin <= height < length):
                    raise ValueError((name, length, modulus, height, hmin))
            cases += 1
    return cases


if __name__ == '__main__':
    parser = ArgumentParser(description=__doc__)
    parser.add_argument('max_modulus', type=int)
    parser.add_argument('--every-height', action='store_true')
    args = parser.parse_args()
    total = 0
    for q in range(1, args.max_modulus + 1):
        total += check(q, args.every_height)
    print(f'{total} triples checked for each of the two tests, moduli 1 to {args.max_modulus}.')
