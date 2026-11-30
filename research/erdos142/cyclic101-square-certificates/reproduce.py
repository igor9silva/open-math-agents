"""Generate and independently certify extremal square concentrations modulo 101."""
import argparse
from pathlib import Path
import os
import subprocess
import tempfile

from PackRecognized import pack

ROOT = Path(__file__).resolve().parent
EXPLICIT = {583397,1279737,1335759,1481521,2385369}


def build(source, name, scratch):
    binary = scratch/name
    subprocess.run([os.environ.get("CXX", "c++"), "-std=c++17", "-O3", str(ROOT/source),
                    "-o", str(binary)], check=True)
    return binary


def check(study, scratch, words, binaries, keep):
    target, q = (32,19) if study == "32-upper" else (30 if study == "25" else 31,int(study))
    h = (q+1)//2
    selected = [(size,w) for size,w in words if size>=h]
    explicit_inputs = []
    if study == "22":
        selected = [(k,w) for k,w in selected if w not in EXPLICIT]
        coords = [pow(16,j,101) for j in range(25)]
        quarter = sum(1<<x for x in coords)
        text = scratch/"exceptional-words.txt"
        lines = []
        for w in sorted(EXPLICIT):
            present = sum(1<<x for j,x in enumerate(coords) if w>>j&1)
            lines.append(f"{w} 0 {present:x} {quarter^present:x}\n")
        text.write_text("".join(lines))
        raw = scratch/"five-trees.jsonl"
        subprocess.run([binaries["fixed"],text,raw,"baseline"], check=True)
        explicit = (keep or scratch)/"five-22.bin"
        pack(raw,explicit)
        explicit_inputs.append(explicit)
    entries = scratch/f"roots-{study}.txt"
    entries.write_text("".join(f"{k} {w}\n" for k,w in selected))
    path = (keep or scratch)/f"study-{study}.bin"
    produce = [binaries["produce"], str(target), str(q), str(h), entries, path, "packed"]
    audit = [binaries["check"], "22-all" if study=="22" else study, *explicit_inputs, path]
    if keep:
        subprocess.run(produce, check=True)
        subprocess.run(audit, check=True)
    else:
        os.mkfifo(path)
        with subprocess.Popen(audit) as reader:
            try:
                subprocess.run(produce, check=True)
                if reader.wait():
                    raise RuntimeError("certificate audit failed")
            finally:
                if reader.poll() is None:
                    reader.terminate()
                    reader.wait()


def main():
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("study", nargs="+", choices=("22","23","24","25","32-upper"))
    cli.add_argument("--keep", type=Path, help="save the generated certificate streams in a new directory")
    args = cli.parse_args()
    if args.keep:
        args.keep.mkdir(parents=True,exist_ok=False)
        args.keep = args.keep.resolve()
    with tempfile.TemporaryDirectory(prefix="square-concentration-") as tmp:
        scratch = Path(tmp)
        binaries = {name:build(source,name,scratch) for name,source in
                    (("necklaces","necklaces.cpp"),("produce","producer.cpp"),
                     ("fixed","fixed_roots.cpp"),("check","CheckSquareCertificates.cpp"))}
        wordfile = scratch/"quartic-words.txt"
        with wordfile.open("w") as out:
            subprocess.run([binaries["necklaces"],"list"], stdout=out, check=True)
        words = [tuple(map(int,row.split())) for row in wordfile.read_text().splitlines()]
        for study in dict.fromkeys(args.study):
            check(study,scratch,words,binaries,args.keep)


if __name__ == "__main__":
    main()
