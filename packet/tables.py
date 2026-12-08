"""From the packet root: python3 -B tables.py > tables.tex"""
import csv
import gzip
import json
import sys
from collections import Counter
from pathlib import Path

root = Path(__file__).resolve().parent
six = root / "evidence/six"
seven = root / "certificates"
cover = root / "evidence/circles"


def records(path, sep=","):
    with path.open() as source:
        return list(csv.DictReader(source, delimiter=sep))


def macro(name, body):
    print(r"\newcommand{\%s}{%s}" % (name, body))


def table(name, rows):
    macro(name, "\n" + "\n".join(" & ".join(map(str, row)) + r" \\" for row in rows))


finite = records(six / "orbits.csv")
counts = Counter(row["result"] for row in finite)
assert counts.keys() == {"band", "height", "unsat"}
table("exceptionRows", [(row["n"], "$( %s )$" % ",".join(row[k] for k in "abc"),
                        row["orbit_size"], row["witness_or_bound"])
                       for row in finite if row["result"] == "unsat"])

with gzip.open(seven / "rows.jsonl.gz", "rt") as source:
    primary = [json.loads(line) for line in source]
with (root / "evidence/seven/census.tsv").open() as source:
    checked = {}
    for n, a, b, c, size, method, witness in csv.reader(source, delimiter="\t"):
        assert method in {"order", "wheel", "local-unsat", "reach-unsat", "square-unsat"}
        key = tuple(map(int, (n, a, b, c)))
        assert key not in checked
        checked[key] = (int(size), "positive" if method == "order" else "negative")
for row in primary:
    assert checked.pop((row["n"], *row["triple"])) == (row["orbit_size"], row["status"])
assert not checked
totals = Counter(row["status"] for row in primary)
raw = sum(row["orbit_size"] for row in primary)
for r in records(seven / "counts.tsv", "\t"):
    group = [row for row in primary if row["n"] == int(r["N"])]
    assert len(group) == int(r["orbits"])
    assert sum(row["orbit_size"] for row in group) == int(r["raw_connected"])
    for status in ("positive", "negative", "unknown"):
        assert sum(row["status"] == status for row in group) == int(r[status])
table("finiteRows", [
    (6, max(int(r["n"]) for r in finite), sum(int(r["orbit_size"]) for r in finite),
     len(finite), counts["band"] + counts["height"], counts["unsat"], 0),
    (7, max(r["n"] for r in primary), raw, len(primary),
     totals["positive"], totals["negative"], totals["unknown"])])

planes = records(six / "planes.csv")
rebuilt = records(root / "evidence/circles/representatives.tsv", "\t")
assert Counter((r["e"], r["w"]) for r in planes) == Counter((r["e"], r["w"]) for r in rebuilt)
positive = [r for r in planes if r["w"] != "0"]
macro("planeCount", f"{len(planes):,}")
macro("positivePlanes", f"{len(positive):,}")
macro("widthBound", max(int(r["floor_e_over_w"]) for r in positive))

sys.path.insert(0, str(cover))
from windows import WINDOWS, check

def triple(v):
    return "$(" + ",".join(map(str, v)) + ")$"

empty = records(cover / "bandless.tsv", "\t")
assert {(tuple(int(r["v"+i]) for i in "123"), int(r["e"]),
         tuple(int(r["z"+i]) for i in "123")) for r in empty} == {w[:3] for w in WINDOWS}
data = []
for v, e, z, j, lo, hi in WINDOWS:
    assert max(e / (hi-lo), 5*e*max(v)) <= max(int(r["floor_e_over_w"]) for r in positive)
    data.append((triple(v), e, triple(z), j, f"$({lo},{hi})$", *check(v,e,z,j,lo,hi)))
table("windowRows", data)

# Read the pair-free residuals from the exact line replay.
by_order = {}
for line in (root / "evidence/seven/cover/reference.txt").read_text().splitlines():
    fields = line.split()
    if fields[:1] == ["residual"]:
        n, *jumps = map(int, fields[1:])
        by_order.setdefault(n, []).append(triple(jumps))
table("pairFreeExceptions", [(n, ", ".join(jumps)) for n, jumps in by_order.items()])

# Recover the smallest multiplier giving the actual stored permutation.
small = []
with (root / "evidence/seven/census.tsv").open() as source:
    for n, a, b, c, size, method, witness in csv.reader(source, delimiter="\t"):
        n = int(n)
        if n > 12:
            continue
        vertices = list(map(int, witness.split(",")))
        if method == "order":
            k = next(k for k in range(1, n)
                     if sorted(range(n), key=lambda v: (k*v % n, v)) == vertices)
            entry = f"$K={k}$"
        else:
            assert method == "wheel"
            entry = r"wheel $\{" + witness + r"\}$"
        small.append((n//2, triple((a, b, c)), entry))
table("smallSevenOrders", small)
