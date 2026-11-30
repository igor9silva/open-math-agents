"""Check every ordered pair, the interval endpoints, the Lean words and the digit product."""
import json
from math import gcd
from pathlib import Path
import re


def main():
    root = Path(__file__).resolve().parent
    records = json.loads((root/"witnesses.json").read_text())
    modules = {"compact":"ProdutoCurto10201","extension":"ProdutoEstendido10201","large":"ConjuntoAmplo10201"}
    for name, module in modules.items():
        record = records[name]
        n, pts = record["modulus"], record["points"]
        data = set(pts)
        assert n == 101**2 and pts == sorted(data) and len(pts) == record["size"]
        assert pts[0] == 0 and pts[-1]+1 == record["width"] <= n
        assert gcd(record["multiplier"],n) == 1
        for a in pts:
            for b in pts:
                if a != b and (2*b-a)%n in data and (3*b-2*a)%n in data:
                    raise ValueError(f"{name} contains a progression beginning {a}, {b}")
        source = (root/"lean"/(module+".lean")).read_text()
        (word,) = re.findall(r"^def word : ℕ := (0x[0-9a-f]+)$", source, re.MULTILINE)
        assert int(word,16) == sum(1<<x for x in pts)
        if name == "extension":
            product = record["product"]
            reps = json.loads((root/"representatives.json").read_text())["representative_masks"]
            low = {x for x in range(101) if int(reps[product["low_id"]])>>x & 1}
            high = {product["high_scale"]*x%101 for x in range(101) if int(reps[product["high_id"]])>>x & 1}
            assert low == set(product["low"]) and high == set(product["high"])
            base = {x+101*y for x in low for y in high}
            extra = set(product["additions"])
            assert len(base) == 961 and len(extra) == 15 and all(x%101 not in low for x in extra)
            assert {(record["multiplier"]*x-record["subtracted"])%n for x in base|extra} == data
        print(f"{name}: verified {len(pts)} points; {len(pts)*(len(pts)-1)} ordered distinct pairs")


if __name__ == "__main__":
    main()
