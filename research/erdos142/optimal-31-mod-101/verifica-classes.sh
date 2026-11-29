#!/bin/sh
set -eu
if [ "$#" -lt 1 ] || [ "$#" -gt 2 ]; then
  echo "Usage: sh verifica-classes.sh /path/to/formal-conjectures [object-directory]" >&2
  exit 2
fi
sources=$(CDPATH='' cd -- "$(dirname -- "$0")" && pwd)
base=$(CDPATH='' cd -- "$sources/../local-exchanges-and-blocks" && pwd)
project=$(CDPATH='' cd -- "$1" && pwd)
objects=${2:-$(mktemp -d)}
mkdir -p -- "$objects"
objects=$(CDPATH='' cd -- "$objects" && pwd)
author="$objects/anderson-source"
python3 "$sources/ObtemFibras.py" "$author"
cd "$project"
lake env sh -eu -c '
  base=$1
  sources=$2
  author=$3
  objects=$4
  export LEAN_PATH="$objects:${LEAN_PATH:-}"
  compile() {
    location=$1
    shift
    for module in "$@"; do
      lean -j 1 -D Elab.async=false -M 10500 -R "$location" -o "$objects/$module.olean" "$location/$module.lean"
      leanchecker -v "$module"
    done
  }
  compile "$base" CopiasPeriodicas Transferencia PrimosPeriodicos Centros101 Reducao101 CertificadoQuintas Quintas101 CertificadoReflexao ConferenciaReflexao Reflexao101
  compile "$sources" Momentos101 Representantes101 Orbitas101 Centros31 Normaliza31 TransferenciaClasses DadosTrocas101 TrocasClasses101 FamiliaRigida Larguras101
  compile "$author" Seven DigitDef AndersonTransfer
  compile "$sources" Fibras101 Perfil101
' sh "$base" "$sources" "$author" "$objects"
echo "Verified the cyclic classification lemmas and interval applications in $objects"
