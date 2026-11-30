"""Check the constructions using only Python's standard library."""
import argparse
from hashlib import sha256
import json
from math import isqrt
from pathlib import Path
import re


ROOT = Path(__file__).resolve().parent


def words_match(lean_dir, module, sites):
    source = (lean_dir / (module + ".lean")).read_text()
    matches = re.findall(r"^def word : ℕ := (0x[0-9a-f]+)$", source, re.MULTILINE)
    if len(matches) != 1 or int(matches[0], 16) != sum(1 << x for x in sites):
        raise ValueError(f"The Lean word in {module} differs from the arithmetic construction")


def check_pairs(sites, modulus, size, width):
    if len(sites) != size or min(sites) != 0 or max(sites) + 1 != width or width > modulus:
        raise ValueError("Incorrect size, support or width")
    for a in sites:
        for b in sites:
            if a != b and (2*b-a) % modulus in sites and (3*b-2*a) % modulus in sites:
                raise ValueError(f"Four-term progression starting at {a}, {b} modulo {modulus}")
    print(f"{size} sites in [0,{width-1}] modulo {modulus}: {size*(size-1)} ordered pairs checked")


def check_saturated(sites, modulus):
    """Every unselected point completes three old sites or a short-order cycle."""
    full = (1 << modulus) - 1
    word = sum(1 << x for x in sites)
    blocked = word
    def turn(shift):
        shift %= modulus
        return ((word >> shift) | (word << (modulus-shift))) & full
    for d in range(1, modulus):
        offsets = {i*d % modulus for i in range(4)}
        for position in offsets:
            excluded = full
            for s in offsets - {position}:
                excluded &= turn(s-position)
            blocked |= excluded
        if blocked == full:
            print(f"All {modulus-len(sites)} missing sites individually create a progression")
            return
    raise ValueError("The set admits an additional point")


def run(lean_dir):
    data = json.loads((ROOT / "witnesses.json").read_text())
    p = data["prime"]
    assert p == 3259 and all(p % d for d in range(2, isqrt(p)+1))
    low = {(data["multiplier"]*pow(x, data["index"], p) + data["offset"]) % p for x in range(p)}
    two = low | {p+x for x in low}
    outside = data["outside"]
    alternate = {(3**outside["coset"])*pow(x,6,p) % p for x in range(p)}
    holes = {int(r):h for r,h in outside["holes"].items()}
    assert holes.keys() == alternate and set(holes.values()) <= {0,1,2}
    extra, start = outside["extra"], outside["start"]
    assert extra % p not in alternate
    enlarged = {(v-start)%(3*p) for r,h in holes.items() for v in (r,r+p,r+2*p) if v%3 != h}
    enlarged.add((extra-start)%(3*p))
    assert len(data["repaired"]) == len(set(data["repaired"])) == 971
    for name, sites, n, count, width in (
            ("SextasPotencias3259", low, p, 544, 3206),
            ("ProdutoDasSextasPotencias", two, 3*p, 1088, 6465),
            ("UmaExcecao7318", enlarged, 3*p, 1089, 7318),
            ("ReparoCurto971", set(data["repaired"]), data["repair_modulus"], 971, data["repair_width"])):
        check_pairs(sites, n, count, width)
        words_match(lean_dir, name, sites)
    assert max(next(j for j in range(54) if (s+j) % p in low) for s in range(p)) == 53
    for r in low:
        assert len({x for x in (r, r+p, r+2*p) if x in two}) == 2
    check_saturated(two, 3*p)
    exchange = data["exchange"]
    new, removed, added = map(set, (data["repaired"], exchange["removed"], exchange["added"]))
    assert len(removed) == 10 and len(added) == 11 and removed.isdisjoint(new) and added <= new
    old = sorted((new-added) | removed)
    assert len(old) == 970
    digest = sha256((" ".join(map(str, old))+"\n").encode()).hexdigest()
    assert digest == exchange["previous_sha256"]
    check_pairs(set(old), data["repair_modulus"], 970, data["repair_width"])
    print("Verified the affine sixth-power formula, the 53-site gap and the ten-for-eleven exchange")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--lean", type=Path, default=ROOT / "lean")
    run(parser.parse_args().lean)
