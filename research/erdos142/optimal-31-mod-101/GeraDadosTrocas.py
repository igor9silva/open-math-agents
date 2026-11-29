"""Make compact, untrusted input for the kernel-checked single-exchange certificates."""

from argparse import ArgumentParser
from pathlib import Path

from TrocasClasses import P, analyze, coordinates, edges, load_rows


def chunks(values, n):
    return [values[i:i+n] for i in range(0, len(values), n)]


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("log", type=Path)
    parser.add_argument("destination", type=Path)
    args = parser.parse_args()
    paths = {}
    for a in range(P):
        for d in range(1, P):
            edge = frozenset((a+d*k) % P for k in range(4))
            paths.setdefault(edge, (a,d))
    all_edges = edges()
    assert paths.keys() == all_edges
    incident = [[edge-{y} for edge in all_edges if y in edge] for y in range(P)]
    data = [analyze(frozenset(row), incident) for row in load_rows([args.log])]
    rows = coordinates(data)
    assert len(rows) == 16
    parts = [
        "import Representantes101",
        "",
        "/-! For each proposed new point, two four-term progressions certify all excluded swaps. -/",
        "namespace Erdos142ExchangeData",
        "open Erdos142Reduction",
        "",
        "structure Move where",
        "  x : G",
        "  y : G",
        "  dest : Fin 16",
        "  slope : G",
        "  shift : G",
        "  deriving DecidableEq",
        "",
        "private def table : List (List Move) := ["]
    moves = []
    for row in rows:
        moves.append("  [" + ", ".join("⟨" + ",".join(map(str, m)) + "⟩" for m in row) + "]")
    parts += [",\n".join(moves) + "]",
              "", "def row (i : Fin 16) : List Move := table.getD i.val []",
              "", "private def certificates : List (List ℕ) := ["]
    tables = []
    for entry in data:
        packed = []
        for y in range(P):
            if y not in entry.covers:
                packed.append(0)
                continue
            triple1, triple2 = entry.covers[y]
            a, d = paths[triple1 | {y}]
            b, e = paths[triple2 | {y}]
            packed.append(a + P*d + P**2*b + P**3*e)
        lines = [", ".join(map(str, chunk)) for chunk in chunks(packed, 12)]
        tables.append("  [" + ",\n   ".join(lines) + "]")
    parts += [",\n".join(tables) + "]", "",
              "def certificate (i : Fin 16) (y : G) : ℕ :=",
              "  ((certificates.getD i.val []).getD y.val 0)", "",
              "end Erdos142ExchangeData", ""]
    args.destination.write_text("\n".join(parts), encoding="utf-8")


if __name__ == "__main__":
    main()
