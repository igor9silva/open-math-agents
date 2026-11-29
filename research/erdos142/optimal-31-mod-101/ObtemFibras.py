"""Fetch and authenticate the three upstream source files for Anderson's transfer lemma."""

from argparse import ArgumentParser
from hashlib import sha256
from pathlib import Path
from urllib.request import Request, urlopen

COMMIT = "410b63617430fabb2abfd802700a79294748e4f3"
BASE = f"https://raw.githubusercontent.com/connoranderson/open-math-agents/{COMMIT}/research/erdos-142/seven/"
FILES = {
    "Seven.lean": ("Seven.lean", "1992c979cab011de0c3c49412ab3eb965e2bd07973e4681faa32285b856545ac"),
    "DigitDef.lean": ("cyclic/DigitDef.lean", "8451a9594049a3aaa01e292b9949e73a2604cd1de8cc414e0b339117fd44d970"),
    "AndersonTransfer.lean": ("cyclic/Transfer.lean", "508de24bfdedb597ba65d4803bd89e6750362c102d7d61b4ee1eed03b751b35a"),
}


def main():
    parser=ArgumentParser(description=__doc__)
    parser.add_argument("directory",type=Path)
    args=parser.parse_args()
    args.directory.mkdir(parents=True,exist_ok=True)
    for name,(remote,digest) in FILES.items():
        dest=args.directory/name
        if dest.exists():
            contents=dest.read_bytes()
        else:
            with urlopen(Request(BASE+remote,headers={"User-Agent":"Erdos142-proof-reproduction"}),timeout=30) as response:
                contents=response.read()
        if sha256(contents).hexdigest()!=digest:
            raise SystemExit(f"Source fingerprint mismatch for {name}")
        if not dest.exists():
            dest.write_bytes(contents)
        print("verified upstream source",name,digest)


if __name__=="__main__":
    main()
