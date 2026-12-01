"""Generate equality certificates after requiring a start at each end of a shortest interval."""
from interval_colors import build

# Integer masks for the three occupied sets in the paper.
PATTERNS = {
    46: (17, [(0,2,3,4,7,8,9,11)]),
    55: (21, [(0,1,2,5,6,7,9,10,12), (0,2,3,5,6,7,10,11,12)]),
}


def row_mask(step, starts):
    return sum(1 << x for x in {a+j*step for a in starts for j in range(3)})


def render(tree, fixed, width, step):
    if isinstance(tree, list):
        groups = [[x] for x in fixed]
        groups += [[x for x in range(width-2*step) if group >> x & 1] for group in tree]
        return "(.colors " + str(groups) + ")"
    if "model" in tree:
        return ".full"
    x = tree["x"]
    return f'(.split {x} {render(tree["yes"],fixed+(x,),width,step)} {render(tree["no"],fixed,width,step)})'


def prepare_endpoints(out):
    schedule = {}
    results = []
    imports = []
    for width,k in [(46,8),(55,9)]:
        expected_step, patterns = PATTERNS[width]
        masks = [row_mask(expected_step,pts) for pts in patterns]
        models = "[" + ", ".join(f"({expected_step},{mask})" for mask in masks) + "]"
        names = []
        for s in range(1,(width+1)//2):
            name = f"EndpointW{width}S{s:02}"
            tree = build(width,s,k,endpoints=True)
            last = width-1-2*s
            run = 1 | (1 << s) | (1 << (2*s))
            w = run | (run << last)
            term = render(tree,tuple(sorted({0,last})),width,s)
            lines = ["import EndpointClasses", f"namespace {name}", "open ParallelTriples.Interval",
                     "set_option maxHeartbeats 0", "set_option maxRecDepth 100000",
                     "private def cert : EndpointTree := "+term,
                     f"theorem result : Classified {models} {width} {s} {k} {w} 0 :=",
                     f"  checkedEndpoints {models} cert (by decide +kernel)", "#print axioms result",
                     f"end {name}"]
            (out/(name+".lean")).write_text("\n".join(lines)+"\n")
            schedule[name] = ["EndpointClasses"]
            imports.append(name)
            names.append((s,name))
        limit = (width-1)//2
        results.extend([f"def models{width} : List (ℕ × ℕ) := {models}",
                        f"theorem equality{width} (s : ℕ) (pos : 0 < s) {{A : Finset ℕ}} (safe : Free A)",
                        f"    (extent : A ⊆ range {width}) (many : {k} ≤ (startSet {width} s A).card) :",
                        f"    Matches models{width} {width} s A := by",
                        f"  by_cases small : s ≤ {limit}",
                        f"  · apply from_endpoints (width := {width-1}) safe extent (fun B h => bound{width-1} s pos h) many",
                        "    interval_cases s <;> first", "      | omega",
                        *(f"      | exact {name}.result" for _,name in names),
                        f"  · simp [startSet,show {width}-2*s = 0 by omega] at many",
                        f"#print axioms equality{width}"])
        for j,mask in enumerate(masks,1):
            results.extend([f"theorem example{width}_{j} : Free (points {width} {mask}) ∧",
                            f"    (startSet {width} {expected_step} (points {width} {mask})).card = {k} :=",
                            "  ⟨free_points (by decide +kernel), by decide +kernel⟩",
                            f"#print axioms example{width}_{j}"])
    final = "SharpIntervalClassification"
    lines = ["import AllIntervalBounds", *("import "+name for name in imports),
             "namespace ParallelTriples.Interval", "open Finset", "set_option maxHeartbeats 0",
             "set_option maxRecDepth 100000", *results, "end ParallelTriples.Interval"]
    (out/(final+".lean")).write_text("\n".join(lines)+"\n")
    schedule[final] = ["AllIntervalBounds", *imports]
    return schedule
