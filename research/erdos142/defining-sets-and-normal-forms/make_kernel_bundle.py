"""Make a standalone Lean replay bundle for one subtree or an entire eight-clue root."""
import argparse
from hashlib import sha256
import json
import mmap
from pathlib import Path
import shutil
import tempfile

from geometry import FIELD, check_geometry

ROOT = Path(__file__).resolve().parent


def literal(n):
    return f'(certWord% "{n:x}")'


def segment_source(name, tree, positive, negative, solution, count):
    columns = [bytearray() for _ in range(10)]
    code = bytearray()
    tags = []

    def visit(node, yes, no):
        if isinstance(node[0], int):
            x, left, right = node
            if not 0 <= x < 101 or (yes | no) >> x & 1:
                raise ValueError("invalid branch")
            code.append(x)
            visit(left, yes | 1 << x, no)
            visit(right, yes, no | 1 << x)
            return
        code.append(255)
        if node[0] == "E":
            if len(node) != 2 or int(node[1], 16) != yes or yes != solution:
                raise ValueError("incorrect exceptional leaf")
            tags.append((len(columns[0]) // 16, yes))
            values = [0] * 8
        else:
            if node[0] != "G" or len(node) != 8:
                raise ValueError("invalid coloring leaf")
            possible, *planes = (int(s, 16) for s in node[1:])
            if yes & ~possible or no & possible or possible & ~FIELD or any(v & ~possible for v in planes):
                raise ValueError("incorrect leaf masks")
            values = [FIELD, possible, *planes]
        for col, word in zip(columns, [yes, no, *values], strict=True):
            col.extend(word.to_bytes(16, "little"))

    visit(tree, positive, negative)
    if len(columns[0]) != 16*count or len(tags) > 1:
        raise ValueError("incorrect number of leaves")
    yes, no, mode, possible, *planes = [int.from_bytes(b, "little") for b in columns]
    while planes and not planes[-1]:
        planes.pop()
    check_geometry(count, yes, no, possible, planes, 30, mode)
    lines = [
        "import LiteraisDeCertificados101", "import ExtensoesDeUmNucleo101",
        "import PassosEmQuatroGrupos101", f"namespace {name}",
        "open Finset Erdos142Reduction Erdos142Packed Erdos142CoreExtensions Erdos142SquareExamples",
        "open Erdos142ParallelColors (Cases)", "set_option maxHeartbeats 0",
        "set_option maxRecDepth 250000", "set_option exponentiation.threshold 5000000",
        f'private def c : Cases := certTree% "{code.hex()}"',
        f"private def t : Layout := ⟨{count},{literal(yes)},{literal(no)}⟩",
        f"private def s : Sheet := ⟨{literal(possible)},[{','.join(map(literal, planes))}]⟩",
        f"private theorem paths : layout c {positive:#x} {negative:#x}=t := by decide +kernel",
        "private theorem budget : outOfRange t.rows 30 s=0 := by decide +kernel",
        *(f"private theorem sep{i} : collision25 t.rows t.present s {i} := by decide +kernel"
          for i in (1, 26, 51, 76)),
        "private theorem separated : ∀r : G,r≠0 → collision t.rows t.present s r=0 :=",
        "  collision_all sep1 sep26 sep51 sep76",
    ]
    target = f"theorem certify : CompletionList {positive:#x} {negative:#x} 30 [{solution:#x}] := by"
    if tags:
        j, word = tags[0]
        lines += [
            f"private def mode : ℕ := {literal(mode)}",
            f"private def tags : List (ℕ × ℕ) := [({j},{word:#x})]",
            "private theorem flat : spin t.rows mode 1=mode := by decide +kernel",
            "private theorem covered : mode &&& missing t.rows t.present t.absent s=0 := by decide +kernel",
            "private theorem markers : (mode ||| tagsMask tags) &&& fence t.rows 1=fence t.rows 1 := by decide +kernel",
            "private theorem forced : ∀ q∈tags,∀ x : G,x∈decoded q.2 → readAt t.present q.1 x=true := by decide +kernel",
            "private theorem closed : ∀ q∈tags,saturatedWord q.2 := by decide +kernel",
            f"private theorem listed : ∀ q∈tags,q.2∈([{solution:#x}] : List ℕ) := by decide +kernel",
            target, "  exact tree_completions paths flat ⟨covered,budget,separated⟩ markers forced closed listed",
        ]
    else:
        lines += ["private theorem covered : missing t.rows t.present t.absent s=0 := by decide +kernel",
                  target, "  intro A safe fixed denied large",
                  "  have h := tree_cap c _ _ t s 30 paths covered budget separated A safe fixed denied",
                  "  omega"]
    return "\n".join([*lines, "#print axioms certify", f"end {name}", ""])


def root_source(stem, row, positive, solution, names):
    seen = set()

    def proof(node, yes, no):
        if isinstance(node, int):
            if node in seen:
                raise ValueError("reused segment")
            seen.add(node)
            _, _, _, p, z = row["segments"][node]
            if (int(p, 16), int(z, 16)) != (yes, no):
                raise ValueError("segment starts at the wrong node")
            return names[node] + ".certify"
        x, left, right = node
        if not 0 <= x < 101 or (yes | no) >> x & 1:
            raise ValueError("invalid split between segments")
        a = proof(left, yes | 1 << x, no)
        b = proof(right, yes, no | 1 << x)
        return f"(split_completions {yes:#x} {no:#x} 30 [{solution:#x}] {x} {a} {b})"

    term = proof(row["tree"], positive, 0)
    if seen != set(range(len(names))):
        raise ValueError("incomplete root")
    name = stem + "Completo"
    lines = [*(f"import {mod}" for mod in names), f"namespace {name}",
             "open Finset Erdos142CoreExtensions Erdos142SquareExamples Erdos142Reduction",
             "set_option maxHeartbeats 0", "set_option maxRecDepth 250000",
             f"private theorem allLeaves : CompletionList {positive:#x} 0 30 [{solution:#x}] := {term}",
             f"theorem unique (A : Finset G) (safe : Free A) (clues : decoded {positive:#x}⊆A) (large : 31≤A.card) :",
             f"    A=decoded {solution:#x} := by",
             "  obtain ⟨w,hw,eq⟩:=positive_completions allLeaves safe clues (by omega)",
             "  simp only [List.mem_singleton] at hw", "  simpa only [hw] using eq",
             "#print axioms unique", f"end {name}"]
    return "\n".join([*lines, ""])


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("trees", type=Path, help="raw JSONL produced by verify_eight.py --keep-trees")
    parser.add_argument("output", type=Path, help="new directory for the replay bundle")
    parser.add_argument("class_index", choices=("5", "7"))
    group = parser.add_mutually_exclusive_group(required=True)
    group.add_argument("--part", type=int, help="zero-based segment number")
    group.add_argument("--all", action="store_true", help="emit every segment and the theorem joining them")
    args = parser.parse_args()
    if not __debug__:
        raise RuntimeError("run without Python's -O option")
    if args.output.exists():
        parser.error("the output directory already exists")
    index = json.loads((ROOT / "kernel_index.json").read_text())
    item = json.loads((ROOT / "defining_sets.json").read_text())[args.class_index]
    positive = sum(1 << x for x in item["eight"])
    solution = int(item["representative"], 16)
    stem = f"OitoIrrestritosC{int(args.class_index):02d}"
    row = index["roots"][args.class_index]
    names = [f"{stem}K{j}P00" for j in range(len(row["segments"]))]
    if args.part is not None and not 0 <= args.part < len(names):
        parser.error(f"segment must be between 0 and {len(names)-1}")
    with args.trees.open("rb") as f, mmap.mmap(f.fileno(), 0, access=mmap.ACCESS_READ) as data:
        if sha256(data).hexdigest() != index["sha256"]:
            raise ValueError("raw search file does not match the published index")
        with tempfile.TemporaryDirectory(dir=args.output.parent) as tmp:
            dest = Path(tmp) / "bundle"
            shutil.copytree(ROOT / "lean", dest / "lean")
            for filename in ("verify.py", "replay_exact.lean", "modules.tsv"):
                shutil.copyfile(ROOT / filename, dest / filename)
            with (dest / "modules.tsv").open("a") as manifest:
                def write(name, source):
                    encoded = source.encode()
                    (dest / "lean" / (name + ".lean")).write_bytes(encoded)
                    manifest.write(f"{name}\t{sha256(encoded).hexdigest()}\tlocal\n")
                for j in range(len(names)) if args.all else [args.part]:
                    start, end, count, p, z = row["segments"][j]
                    write(names[j], segment_source(names[j], json.loads(data[start:end]),
                                                  int(p, 16), int(z, 16), solution, count))
                endpoint = stem + "Completo" if args.all else names[args.part]
                if args.all:
                    write(endpoint, root_source(stem, row, positive, solution, names))
            dest.rename(args.output)
    print(f"Replay with python3 {args.output}/verify.py /path/to/formal-conjectures --endpoint {endpoint}")


if __name__ == "__main__":
    main()
