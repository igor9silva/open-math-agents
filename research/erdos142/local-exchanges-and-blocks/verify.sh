#!/bin/sh
set -eu
if [ "$#" -lt 1 ] || [ "$#" -gt 2 ]; then
    echo 'Usage: sh verify.sh /path/to/formal-conjectures [output-directory]' >&2
    exit 2
fi
sources=$(CDPATH='' cd -- "$(dirname -- "$0")" && pwd)
project=$(CDPATH='' cd -- "$1" && pwd)
objects=${2:-$(mktemp -d)}
mkdir -p -- "$objects"
objects=$(CDPATH='' cd -- "$objects" && pwd)
cd "$project"
lake env sh -eu -c '
    sources=$1
    objects=$2
    export LEAN_PATH="$objects:${LEAN_PATH:-}"
    for module in Trocas147 TrocasSeis Blocos147 Dupla147 CopiasPeriodicas Transferencia LinhasIndependentes Paletas147 Exemplos147 PrimosPeriodicos ModulosPeriodicos LinhasPorPeriodo Ciclico101 JanelaDupla Certificado32 Intervalo32 Centros101 Reducao101 CertificadoQuintas Quintas101 CertificadoReflexao ConferenciaReflexao Reflexao101; do
        lean -j 1 -D Elab.async=false -M 6500 -R "$sources" \
            -o "$objects/$module.olean" "$sources/$module.lean"
        leanchecker -v "$module"
    done
' sh "$sources" "$objects"
echo "Verified objects in $objects"
