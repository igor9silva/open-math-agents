"""Pack exclusion leaves and explicitly forced maximal sets in preorder."""
import json
from pathlib import Path
import struct
import sys


def encode(word, tree):
    field = (1 << 101) - 1
    branches = bytearray()
    columns = [bytearray() for _ in range(8)]
    scopes = set()
    plane_count = 0

    def visit(node):
        nonlocal plane_count
        if isinstance(node[0], int):
            site, left, right = node
            if not 0 <= site < 101:
                raise ValueError("invalid branch site")
            branches.append(site)
            visit(left)
            visit(right)
            return
        kind, *encoded = node
        values = [int(v, 16) for v in encoded]
        if kind == "E" and len(values) == 1:
            branches.append(254)
            values += [0] * 6
        elif kind in {"Q", "G"} and len(values) == 7:
            branches.append(255)
        else:
            raise ValueError("invalid terminal")
        scopes.add(kind != "Q")
        values.insert(0, field if kind != "Q" else 0)
        for i, (column, value) in enumerate(zip(columns, values, strict=True)):
            if not 0 <= value <= field:
                raise ValueError("mask outside the field")
            column.extend(value.to_bytes(16, "little"))
            if i >= 2 and value:
                plane_count = max(plane_count, i - 1)

    visit(tree)
    n = len(columns[0]) // 16
    if len(branches) != 2*n-1:
        raise ValueError("wrong tree shape")
    scope = 0 if len(scopes) == 2 else 1 if True in scopes else 2
    header = struct.pack("<5I", 0x31435041, word, n, scope, plane_count)
    return header + branches + b"".join(columns[int(scope != 0):plane_count+2])


def pack(source, output):
    with Path(source).open() as records, Path(output).open("wb") as binary:
        for line in records:
            word, stage, tree = json.loads(line)
            if stage != 0:
                raise ValueError("expected an entire quartic root")
            binary.write(encode(word, tree))


if __name__ == "__main__":
    pack(*sys.argv[1:])
