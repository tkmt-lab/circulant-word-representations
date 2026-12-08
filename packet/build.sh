#!/usr/bin/env bash
# Run with bash from any directory. The output directory must be new.
set -euo pipefail
root=$(cd -- "$(dirname -- "$0")" && pwd -P)
mkdir -- "${1:?supply a new output directory}"
cd -- "$1"
cp -- "$root"/{paper,related-work,paired-proofs,pair-free-proof}.tex .
python3 -B "$root/tables.py" > tables.tex
if [[ -f "$root/tables.tex" ]]; then cmp "$root/tables.tex" tables.tex; fi
export SOURCE_DATE_EPOCH=1764547200 FORCE_SOURCE_DATE=1 TZ=UTC LC_ALL=C
pdflatex -no-shell-escape -halt-on-error -interaction=batchmode paper.tex
pdflatex -no-shell-escape -halt-on-error -interaction=batchmode paper.tex
if grep -E 'undefined (references|on input line)|multiply defined|Rerun to get|Overfull ' paper.log; then
  exit 1
fi
