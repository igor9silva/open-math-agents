"""Verify a point list, select a short affine image, then emit a concrete kernel proof."""
import argparse
import json
from math import gcd
from pathlib import Path

from lift import N, check_pairs, mask_of


def shortest_image(points):
    best_span = N + 1
    best = None
    # Multiplication by -1 preserves circular gaps. Include its reflected
    # affine image implicitly by testing just one unit per signed pair.
    for unit in range(1, N // 2 + 1):
        if gcd(unit, N) != 1:
            continue
        ordered = sorted(x * unit % N for x in points)
        prev = ordered[-1] - N
        for x in ordered:
            width = N - (x - prev) + 1
            if width < best_span:
                best_span = width
                best = (unit, x)
            prev = x
    unit, origin = best
    return unit, origin, sorted((x * unit - origin) % N for x in points)


def main():
    parser = argparse.ArgumentParser(__doc__)
    parser.add_argument("points", type=Path)
    parser.add_argument("name")
    parser.add_argument("--directory", type=Path, required=True)
    parser.add_argument("--data", type=Path, required=True)
    args = parser.parse_args()
    original = list(map(int, args.points.read_text().split()))
    if not original or len(set(original)) != len(original) or any(x < 0 or x >= N for x in original):
        raise ValueError("invalid or duplicate points")
    check_pairs(set(original))
    unit, origin, points = shortest_image(original)
    check_pairs(set(points))
    size = len(points)
    width = points[-1] + 1
    args.data.write_text(json.dumps(dict(modulus=N, size=size, width=width, multiplier=unit,
                                         subtracted=origin, points=points), indent=1) + "\n")
    source = f"""import RotacoesCiclicas

namespace {args.name}
open Erdos142CyclicWords Erdos142Periodic Erdos142Transfer
set_option maxRecDepth 500000
set_option maxHeartbeats 0

def word : ℕ := 0x{mask_of(points):x}
def S := digits {width} word

private theorem all_steps : window {N} word 14 0=true := by decide +kernel
theorem size : S.card={size} := by decide +kernel
theorem cyclic : CyclicFree 4 {N} (Lift (S : Set ℕ)) :=
  cyclic_of_window (by decide) all_steps

theorem interval (t : ℕ) : {size} * Set.IsAPOfLengthFree.maxCard 4 t ≤
    Set.IsAPOfLengthFree.maxCard 4 ((t-1)*{N}+{width}) := by
  rw [←size]
  exact transfer (L:={width-1}) (by decide) (by decide) all_steps t

#print axioms size
#print axioms cyclic
#print axioms interval
end {args.name}
"""
    (args.directory / (args.name + ".lean")).write_text(source)
    print(f"{size} points in [0,{width-1}], after x ↦ {unit}x−{origin} mod {N}", flush=True)


if __name__ == "__main__":
    main()
