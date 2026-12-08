# Reproducing the tables, paper and finite checks

Start in the unpacked packet root on Linux x86-64. Use Bash and an empty temporary directory outside the packet. The commands below use CPython 3.12.14 with assertions enabled, GNU coreutils, a C++17 compiler (g++), and Debian 13 pdfTeX 3.141592653-2.6-1.40.26 (texlive-base, texlive-latex-base and texlive-latex-recommended 2024.20250309-1, lmodern 2.005-1). The build uses the distribution's pdflatex format, Latin Modern fonts, amsmath, amssymb, geometry and hyperref. The independent degree-seven audit uses PyPI python-sat 1.9.dev25 (Glucose 4 and MiniSat 2.2) and six 1.17.0. Installation writes only to the temporary directory.

Run the following as one Bash session.

```bash
set -eu -o pipefail
root=$(pwd -P)
work=$(mktemp -d)
python3 -B verify_manifest.py
bash build.sh "$work/typeset"
cmp tables.tex "$work/typeset/tables.tex"
cmp paper.pdf "$work/typeset/paper.pdf"
sha256sum paper.pdf "$work/typeset/paper.pdf"
cd "$root/evidence/six"
python3 -B finite.py 90 > "$work/orbits.csv"
cmp orbits.csv "$work/orbits.csv"
python3 -B check_finite.py > "$work/finite-check.txt"
cmp finite-check.txt "$work/finite-check.txt"
python3 -B moments.py > "$work/moments.txt"
cmp moments.txt "$work/moments.txt"
python3 -B planes.py > "$work/planes.csv"
cmp planes.csv "$work/planes.csv"
python3 -B four.py abstract
cd "$root"
python3 -B certificates/replay.py certificates/rows.jsonl.gz certificates/proofs.tar.gz
python3 -m pip install --disable-pip-version-check --no-cache-dir --only-binary=:all: --target "$work/deps" 'python-sat==1.9.dev25' 'six==1.17.0'
export PYTHONPATH="$work/deps"
python3 -B evidence/seven/audit.py evidence/seven/census.tsv
python3 -B evidence/seven/families.py
python3 -B evidence/seven/short_orders.py
python3 -B evidence/seven/check_cases.py
python3 -B evidence/seven/cover/verify.py > "$work/cover.txt"
cmp evidence/seven/cover/reference.txt "$work/cover.txt"
python3 -B make_manifest.py > "$work/MANIFEST.json"
cmp MANIFEST.json "$work/MANIFEST.json"
python3 -B verify_manifest.py
```

The table builder reads both seven-regular ledgers by orbit key, compares sizes and decisions, and checks the exact circle widths and the four windows. The finite replay checks positive orders, negative induced subgraphs and unit-propagation hints for the stored refutations. The independent audit regenerates a second set of refutations. Its certificate methods may differ on the same graph. The last family check tests 513 parameter pairs and 27 wheels. The two appendices give the all-order degree-seven proof. The C++17 replay searches the line bounds and finite cases, and the Python replay exhausts the ten remaining orientation searches. check_cases.py compares the decision with the census in both directions on each representative and its unit images.

The manifest lists every regular file by relative path, byte length and SHA-256, with the sole exception of MANIFEST.json itself. An extra file or a duplicate path fails the check. Run build.sh with a new directory name on each invocation. It regenerates tables from evidence and typesets twice with a fixed clock and trailer settings. Other TeX distributions may differ at the byte level.

The [formal sources and toolchain instructions](formal/README.md) are included for a separate Lean build. The [degree-five review](reviews/five.md) records the successful build and axiom audit on the original namespace. CI also ran the default build and axiom audit on the renamed sources.

