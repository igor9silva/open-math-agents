"""Translate packed search trees into independently replayable Lean subtrees."""

import argparse
from bisect import bisect_left
from collections import Counter
from dataclasses import dataclass
import hashlib
import json
from pathlib import Path
import struct


FIELD = (1 << 101) - 1
QUARTICS = [pow(16, i, 101) for i in range(25)]
QUARTIC_MASK = sum(1 << x for x in QUARTICS)
PAGES = (15, 19, 20, 21)
MODEL = 1129532034263330441513347888914
POSITIVE_WORD = 3978393
MAX_TREE = 3500
MAX_GROUP = 5600
PRELUDE = """open Finset Erdos142Reduction Erdos142Packed Erdos142QuarterAtlas
open Erdos142QuarterForest
open Erdos142ParallelColors (Cases)
open Erdos142Streaming (layoutChecksFast)
open Erdos142SplitTrees Erdos142SquareExamples
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option exponentiation.threshold 3500000"""


def save(path, lines):
    path.write_text("\n".join(lines) + "\n")


def wordlit(word):
    return f'(certWord% "{word:x}")'


@dataclass
class Record:
    word: int
    tree: bytes
    rows: int
    mode: int
    columns: list

    def slice(self, first, n):
        begin, end = 16 * first, 16 * (first + n)
        values = [int.from_bytes(c[begin:end], "little") for c in self.columns]
        if self.mode == 0:
            mode = values.pop(0)
        else:
            mode = int.from_bytes(FIELD.to_bytes(16, "little") * n, "little") if self.mode == 1 else 0
        sites, *planes = values
        while planes and not planes[-1]:
            planes.pop()
        return mode, sites, planes


def records(path):
    header = struct.Struct("<5I")
    with path.open("rb") as stream:
        while raw := stream.read(header.size):
            magic, word, n, mode, colors = header.unpack(raw)
            if magic != 0x31435041 or not 1 <= n <= 2000000 or mode > 2 or colors > 6:
                raise ValueError(f"invalid packed header for {word}")
            tree = stream.read(2 * n - 1)
            columns = [stream.read(16 * n) for _ in range((mode == 0) + 1 + colors)]
            if len(tree) != 2 * n - 1 or any(len(c) != 16 * n for c in columns):
                raise ValueError(f"truncated data for {word}")
            yield Record(word, tree, n, mode, columns)


def subtree_ends(tree):
    ends = [0] * len(tree)
    for i in reversed(range(len(tree))):
        if tree[i] in (254, 255):
            ends[i] = i + 1
        elif tree[i] < 101 and i + 1 < len(tree) and ends[i + 1] < len(tree):
            ends[i] = ends[ends[i + 1]]
        else:
            raise ValueError(f"bad tree at offset {i}")
    if ends[0] != len(tree):
        raise ValueError("trailing tree nodes")
    return ends


def balanced(items, operator):
    if len(items) == 1:
        return items[0]
    middle = len(items) // 2
    return f"({operator} {balanced(items[:middle], operator)} {balanced(items[middle:], operator)})"


class ProofWriter:
    def __init__(self, path, page):
        self.path, self.page = path, page
        self.group = self.part = self.count = 0
        self.lines, self.units, self.roots = [], [], []
        self.stats = Counter()

    @property
    def module(self):
        return f"Split101P{self.page}C{self.group:03}"

    def flush(self):
        if self.lines:
            save(self.path / (self.module + ".lean"),
                 ["import SplitClassificationTrees101", f"namespace {self.module}", PRELUDE,
                  *self.lines, f"end {self.module}"])
            self.units.append((self.module, self.count))
            self.group += 1
        self.count, self.part, self.lines = 0, 0, []

    def negative(self, rec, lo, hi, row, n, p, z):
        if self.count and self.count + n > MAX_GROUP:
            self.flush()
        name, fragment = self.module, f"part{self.part}"
        mode, sites, planes = rec.slice(row, n)
        self.lines.extend([
            f"namespace {fragment}", f'private def t : Cases := certTree% "{rec.tree[lo:hi].hex()}"',
            f"private def mode : ℕ := {wordlit(mode)}",
            "private def planes : List ℕ := [" + ",".join(map(wordlit, planes)) + "]",
            f"private def wide : Sheet := ⟨{wordlit(sites & mode)}, planes⟩",
            f"private def narrow : Sheet := ⟨{wordlit(sites & ~mode)}, planes⟩",
            f"private theorem tests : layoutChecksFast (layout t {p} {z}) mode wide narrow 30 17 = true := by decide +kernel",
            f"theorem checked (S : Finset (Finset G)) : Under (Result 30 17 S) {p} {z} :=",
            "  negative t wide narrow tests S", f"end {fragment}"])
        self.part += 1
        self.count += n
        self.stats["negative_leaves"] += n
        return f"({name}.{fragment}.checked _)", name

    def root(self, rec):
        if rec.word >> 18 != self.page:
            raise ValueError("wrong page")
        ends = subtree_ends(rec.tree)
        markers = [i for i, x in enumerate(rec.tree) if x == 254]
        initial = sum(1 << x for i, x in enumerate(QUARTICS) if rec.word & (1 << i))
        denied = QUARTIC_MASK ^ initial
        touched = set()

        def walk(i, row, p, z):
            end = ends[i]
            n = (end - i + 1) // 2
            mark = bisect_left(markers, i)
            has_marker = mark < len(markers) and markers[mark] < end
            if not has_marker and n <= MAX_TREE:
                proof, unit = self.negative(rec, i, end, row, n, p, z)
                touched.add(unit)
                return proof
            x = rec.tree[i]
            if x == 254:
                _, fixed, _ = rec.slice(row, 1)
                if rec.word != POSITIVE_WORD or p != MODEL or fixed != MODEL:
                    raise ValueError("unexpected exceptional placement")
                self.stats["positive_leaves"] += 1
                return "(positive (w := soleMask) (by decide +kernel) sole_known (by simp))"
            if x > 100:
                raise ValueError("expected an internal node")
            right = ends[i + 1]
            left_n = (right - i) // 2
            yes = walk(i + 1, row, p | (1 << x), z)
            no = walk(right, row + left_n, p, z | (1 << x))
            return f"(Erdos142SplitTrees.split {p} {z} {x} {yes} {no})"

        proof = walk(0, 0, initial, denied)
        self.roots.append((rec.word, initial, denied, proof, sorted(touched)))
        self.stats["roots"] += 1

    def finish(self):
        self.flush()
        assemblies = []
        for i in range(0, len(self.roots), 8):
            batch = self.roots[i:i + 8]
            name = f"Split101P{self.page}R{i // 8:02}"
            units = sorted({u for _, _, _, _, imports in batch for u in imports})
            lines = [*("import " + u for u in units), "import SoleQuarticPlacement101",
                     f"namespace {name}", PRELUDE, "open Erdos142SolePlacement"]
            models = "({decoded soleMask} : Finset (Finset G))" if self.page == 15 else "(∅ : Finset (Finset G))"
            names = []
            for w, p, z, proof, _ in batch:
                lines.extend([f"def word{w} : Page (Result 30 17 {models}) {self.page} :=",
                              f"  Page.one {w} (root {w} {p} {z} (by decide +kernel) (by decide +kernel)",
                              f"    {proof})"])
                names.append(f"word{w}")
            lines.extend([f"def group : Page (Result 30 17 {models}) {self.page} :=",
                          "  " + balanced(names, "Page.merge"), f"end {name}"])
            save(self.path / (name + ".lean"), lines)
            assemblies.append((name, units))
        name = f"Split101Page{self.page}"
        lines = [*("import " + u for u, _ in assemblies), f"namespace {name}",
                 PRELUDE, "open Erdos142SolePlacement",
                 f"def checked : Page (Result 30 17 {models}) {self.page} :=",
                 "  " + balanced([u + ".group" for u, _ in assemblies], "Page.merge"),
                 f"theorem covered : required9 {self.page} &&& checked.mask = required9 {self.page} := by decide +kernel",
                 "#print axioms covered", "#print axioms checked", f"end {name}"]
        save(self.path / (name + ".lean"), lines)
        return {"stats": self.stats, "units": self.units, "assemblies": assemblies, "page": name}


def generate(packed, dest, pages=PAGES):
    dest.mkdir(parents=True, exist_ok=True)
    report = {}
    for page in pages:
        path = packed / f"page-{page}.bin"
        writer = ProofWriter(dest, page)
        # Assemble the exceptional word in its own first group for quick independent replay.
        if page == 15:
            exceptional = next(r for r in records(path) if r.word == POSITIVE_WORD)
            writer.root(exceptional)
            writer.flush()
        for r in records(path):
            if page != 15 or r.word != POSITIVE_WORD:
                writer.root(r)
        result = writer.finish()
        result["sha256"] = hashlib.sha256(path.read_bytes()).hexdigest()
        report[str(page)] = result
    return report


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("packed", type=Path)
    parser.add_argument("output", type=Path)
    parser.add_argument("--pages", type=int, nargs="+", choices=PAGES, default=PAGES)
    parser.add_argument("--report", type=Path, required=True)
    args = parser.parse_args()
    result = generate(args.packed, args.output, args.pages)
    args.report.write_text(json.dumps(result, indent=2) + "\n")
    for page, data in result.items():
        print(page, data["stats"], len(data["units"]), "certificate modules")
