"""Verify the deposited manuscripts and their local evidence without network access."""

from hashlib import sha256
from pathlib import Path
from zipfile import ZipFile

ARCHIVE = Path(__file__).resolve().parent
PAPERS = {
    "2612.00512v1": ("four-term-progressions-modulo-101.tex", 1,
                      "524fdd4985a2a55780e5ed8056382166126d19b3"),
    "2612.04823v1": ("sections/formalization.tex", 10,
                      "d3c3f1575f61fd8672ee5406b770d80e53fa118b"),
}


def check(condition, message):
    if not condition:
        raise SystemExit(message)


def verify_inventory(directory):
    paths = set()
    for row in (directory / "SHA256SUMS").read_text(encoding="utf-8").splitlines():
        expected, name = row.split(None, 1)
        path = (directory / name).resolve()
        check(directory in path.parents and name not in paths, f"Bad entry: {name}")
        check(sha256(path.read_bytes()).hexdigest() == expected, f"Bad hash: {path}")
        paths.add(name)
    check(paths, f"Empty inventory: {directory}")
    return paths


def main():
    files = verify_inventory(ARCHIVE)
    expected = {"hexagon.bib", "2612.04823v1/lean-d3c3f157.zip"}
    bib = (ARCHIVE / "hexagon.bib").read_text(encoding="utf-8")
    for version, (source, count, revision) in PAPERS.items():
        paper = ARCHIVE / version
        expected.update(f"{version}/{name}" for name in
                        (f"{version}.pdf", "source.zip", "record.html.txt"))
        check(bib.count("@misc{hexagon:" + version + ",") == 1, f"Citation: {version}")
        check(version in (paper / "record.html.txt").read_text(encoding="utf-8"),
              f"Wrong record: {version}")
        check((paper / f"{version}.pdf").read_bytes().startswith(b"%PDF-"),
              f"Invalid PDF: {version}")
        with ZipFile(paper / "source.zip") as package:
            check(package.testzip() is None and len(package.namelist()) == count,
                  f"Source package: {version}")
            check(revision.encode() in package.read(source), f"Revision: {version}")
        print(f"{version} verified with {count} source file(s)")
    check(files == expected, f"Unexpected inventory: {files ^ expected}")

    for folder, count in (("cyclic101-final-certificates", 203),
                          ("independent-31-enumerations", 160)):
        check(len(verify_inventory(ARCHIVE.parent / folder)) == count, folder)
        print(f"{folder} verified with {count} manifest entries")

    with ZipFile(ARCHIVE / "2612.04823v1/lean-d3c3f157.zip") as package:
        check(package.testzip() is None, "Damaged Lean archive")
        manifest = package.read("prime-row-rigidity/modules.tsv")
        check(sha256(manifest).hexdigest() ==
              "addb4e376d43955886c880ef4c64ee7e34dad6ae7c9746c5798f5c7701d99c77",
              "Unexpected Lean revision")
        rows = manifest.decode().splitlines()
        check(len(rows) == 195, "Wrong module count")
        for row in rows:
            name, digest, origin = row.split("\t")
            directory = "prime-row-rigidity/lean" if origin == "local" else "community"
            data = package.read(f"{directory}/{name}.lean")
            check(sha256(data).hexdigest() == digest, f"Wrong Lean source: {name}")
        print("195 Lean modules verified against the cited manifest")


if __name__ == "__main__":
    main()
