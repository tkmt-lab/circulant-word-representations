"""Check the final ledger and its orbit denominators without rerunning the search."""
import argparse
from collections import Counter
from itertools import combinations
from math import gcd
from pathlib import Path
import gzip
import json
import tarfile
import burnside
import orders
import checks
from clauses import formula, rup
from constraints import fibre_formula, jumps

TABLES = json.loads(Path(__file__).with_name("catalog.json").read_text())["tables"]


def validate(rows, archive):
    if not __debug__:
        raise RuntimeError('replay requires Python assertions')
    proofs = set()
    negative_tables = sorted({r["source"] for r in rows if r["method"]=="catalog"})
    for name in negative_tables:
        matrix = TABLES[name]["rows"]
        tried, witness = checks.scan_orders(matrix,checks.bad_subsets(matrix))
        assert witness is None
    counts = {}
    for m in range(1,31):
        n = 2*m
        group = [r for r in rows if r["n"] == n]
        counts[m] = burnside.all_orbits(n,7)-sum(v for d,v in counts.items() if m%d==0)
        assert len(group) == counts[m]
        remaining = {t for t in combinations(range(1,m),3) if gcd(*t,m)==1}
        for r in group:
            t = tuple(r["triple"])
            orbit = {tuple(sorted(min(x%n, -x%n) for x in (u*d for d in t)))
                     for u in range(1,n) if gcd(n,u)==1}
            assert min(orbit) == t and orbit <= remaining and len(orbit)==r["orbit_size"]
            remaining -= orbit
            assert r["known"] == (m>=7 and (1,2,m-2) in orbit)
            ds = jumps(n,t)
            es = orders.graph(n,ds)
            assert len(es)*2 == 7*n
            if r["status"]=="positive":
                if "k" in r:
                    k = r["k"]
                    assert 0<=k<n
                    order = sorted(range(n),key=lambda v:(k*v%n,v))
                else:
                    order = r["order"]
                orders.check_order(n, es, order)
            elif r["method"]=="catalog":
                assert r["status"]=="negative" and len(r["image"])==len(TABLES[r["source"]]["rows"])
                pairs = checks.compare_pairs(TABLES[r["source"]]["rows"], checks.circulant(n,ds),r["image"])
                assert all(a==b for *_,a,b in pairs)
            elif r["method"] in ("fibre_lrat","reach_lrat"):
                assert r["status"]=="negative"
                cs = (fibre_formula(n,t) if r["method"]=="fibre_lrat" else formula(n,es) + [[1+j] for i,j in es if i == 0])
                assert r["proof"] not in proofs
                proofs.add(r["proof"])
                rup(cs,archive.extractfile(r["proof"]).read())
            else:
                assert r["status"]=="unknown"
        assert not remaining
    assert proofs==set(archive.getnames()) and len(proofs)==len(archive.getnames())
    assert len(rows)==sum(counts.values())
    print("verified",len(rows),dict(Counter(r["status"] for r in rows)))


if __name__ == "__main__":
    p = argparse.ArgumentParser()
    p.add_argument("rows",type=Path)
    p.add_argument("proofs",type=Path)
    a = p.parse_args()
    with (gzip.open if a.rows.suffix==".gz" else open)(a.rows,"rt") as f:
        with tarfile.open(a.proofs,'r:gz') as archive:
            validate([json.loads(line) for line in f],archive)
