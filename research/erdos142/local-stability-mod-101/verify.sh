#!/bin/sh
set -eu
if [ "$#" -lt 1 ] || [ "$#" -gt 2 ]; then
  echo "Usage: sh verify.sh /path/to/formal-conjectures [object-directory]" >&2
  exit 2
fi
here=$(CDPATH='' cd -- "$(dirname -- "$0")" && pwd)
research=$(dirname -- "$here")
project=$(CDPATH='' cd -- "$1" && pwd)
objects=${2:-$(mktemp -d)}
mkdir -p -- "$objects"
objects=$(CDPATH='' cd -- "$objects" && pwd)
python3 - "$research" "$here/modules.tsv" <<'PY'
from pathlib import Path
from hashlib import sha256
import sys
root,table=map(Path,sys.argv[1:])
for line in table.read_text().splitlines():
    parent,module,digest=line.split()
    source=root/parent/(module+'.lean')
    if sha256(source.read_bytes()).hexdigest()!=digest:
        raise SystemExit(f'Input digest mismatch for {source}')
PY
cd "$project"
lake env sh -eu -c '
  base=$1
  sources=$2
  objects=$3
  export LEAN_PATH="$objects:${LEAN_PATH:-}"
  while read -r parent module digest; do
    location="$base/$parent"
    echo "Checking $module"
    lean -j 1 -D Elab.async=false -M 9000 -R "$location" -o "$objects/$module.olean" "$location/$module.lean"
    leanchecker -v "$module"
  done < "$sources/modules.tsv"
' sh "$research" "$here" "$objects"
echo "Verified the shadow counts and the three-deletion stability theorem."
