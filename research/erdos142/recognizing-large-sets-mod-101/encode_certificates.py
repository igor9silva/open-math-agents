"""Encode exhaustive subtrees as packed, independently checkable Lean certificates."""
from hashlib import sha256
from geometry import FIELD, check_geometry


def literal(word):
    return f'(certWord% "{word:x}")'


def separation_lines():
    return [
        *(f"private theorem sep{start} : collision25 t.rows t.present s {start} := by decide +kernel"
          for start in (1, 26, 51, 76)),
        "private theorem separated : ∀r : G,r≠0 → collision t.rows t.present s r=0 :=",
        "  collision_all sep1 sep26 sep51 sep76",
    ]


def encode_root(row, tree, output):
    expected = sorted(int(w, 16) for w in row["solutions"])
    solutions = "[" + ",".join(map(hex, expected)) + "]"
    found = []
    pending = iter(row["pieces"])
    total = {}

    def measure(node):
        count = 1 if isinstance(node[0], str) else measure(node[1]) + measure(node[2])
        total[id(node)] = count
        return count

    def emit(node, pos, neg):
        record = next(pending)
        name = record["module"]
        columns = [bytearray() for _ in range(10)]
        code = bytearray()
        tags = []

        def visit(part, yes, no):
            if not isinstance(part[0], str):
                x, a, b = part
                assert 0 <= x < 101 and not ((yes | no) >> x & 1)
                code.append(x)
                visit(a, yes | 1 << x, no)
                visit(b, yes, no | 1 << x)
                return
            assert not yes & no
            code.append(255)
            if part[0] == "E":
                w = int(part[1], 16)
                assert len(part) == 2 and w == yes and w.bit_count() == 31
                tags.append((len(columns[0]) // 16, w))
                found.append(w)
                entries = [0] * 8
            else:
                assert part[0] == "G" and len(part) == 8
                can, *planes = map(lambda s: int(s, 16), part[1:])
                assert not (yes & ~can or no & can or can & ~FIELD)
                assert all(not p & ~can for p in planes)
                entries = [FIELD, can, *planes]
            for buf, mask in zip(columns, [yes, no, *entries], strict=True):
                buf.extend(mask.to_bytes(16, "little"))

        visit(node, pos, neg)
        n = record["leaves"]
        assert n == len(columns[0]) // 16
        yes, no, mode, can, *planes = [int.from_bytes(b, "little") for b in columns]
        while planes and not planes[-1]:
            planes.pop()
        check_geometry(n, yes, no, can, planes, 30, mode)
        lines = [
            "import LiteraisDeCertificados101", "import ExtensoesDeUmNucleo101",
            "import PassosEmQuatroGrupos101", f"namespace {name}",
            "open Finset Erdos142Reduction Erdos142Packed Erdos142CoreExtensions Erdos142SquareExamples",
            "open Erdos142ParallelColors (Cases)", "set_option maxHeartbeats 0",
            "set_option maxRecDepth 250000", "set_option exponentiation.threshold 5000000",
            f'private def c : Cases := certTree% "{code.hex()}"',
            f"private def t : Layout := ⟨{n},{literal(yes)},{literal(no)}⟩",
            f"private def s : Sheet := ⟨{literal(can)},[{','.join(map(literal,planes))}]⟩",
            f"private theorem paths : layout c {pos:#x} {neg:#x}=t := by decide +kernel",
            "private theorem budget : outOfRange t.rows 30 s=0 := by decide +kernel",
            *separation_lines(),
        ]
        target = f"theorem certify : CompletionList {pos:#x} {neg:#x} 30 {solutions} := by"
        if tags:
            lines += [
                f"private def mode : ℕ := {literal(mode)}",
                "private def tags : List (ℕ × ℕ) := [" + ",".join(f"({j},{w:#x})" for j,w in tags) + "]",
                "private theorem flat : spin t.rows mode 1=mode := by decide +kernel",
                "private theorem covered : mode &&& missing t.rows t.present t.absent s=0 := by decide +kernel",
                "private theorem markers : (mode ||| tagsMask tags) &&& fence t.rows 1=fence t.rows 1 := by decide +kernel",
                "private theorem forced : ∀ q∈tags,∀ x : G,x∈decoded q.2 → readAt t.present q.1 x=true := by decide +kernel",
                "private theorem closed : ∀ q∈tags,saturatedWord q.2 := by decide +kernel",
                f"private theorem listed : ∀ q∈tags,q.2∈({solutions} : List ℕ) := by decide +kernel",
                target, "  exact tree_completions paths flat ⟨covered,budget,separated⟩ markers forced closed listed",
            ]
        else:
            lines += [
                "private theorem covered : missing t.rows t.present t.absent s=0 := by decide +kernel",
                target, "  intro A safe fixed denied large",
                "  have h := tree_cap c _ _ t s 30 paths covered budget separated A safe fixed denied",
                "  omega",
            ]
        data = ("\n".join([*lines, "#print axioms certify", f"end {name}"])+"\n").encode()
        if sha256(data).hexdigest() != record["sha256"] or len(tags) != record["exceptions"]:
            raise ValueError("Certificate source differs from its verified edition: " + name)
        (output / (name + ".lean")).write_bytes(data)
        return record

    offset = 0

    def split(node, yes, no):
        nonlocal offset
        count = total[id(node)]
        target = row["pieces"][offset]["leaves"]
        if count == target:
            emit(node, yes, no)
            offset += 1
            return
        if count < target or isinstance(node[0], str):
            raise ValueError("invalid subtree partition")
        x, left, right = node
        if not 0 <= x < 101 or (yes | no) >> x & 1:
            raise ValueError("invalid split at certificate boundary")
        split(left, yes | 1 << x, no)
        split(right, yes, no | 1 << x)

    if measure(tree) != row["leaves"]:
        raise ValueError("unexpected number of leaves")
    split(tree, int(row["core"], 16), int(row.get("negative", "0"), 16))
    if sorted(found) != expected or offset != len(row["pieces"]):
        raise ValueError("unexpected completions or certificate count")
