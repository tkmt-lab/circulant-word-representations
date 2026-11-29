"""Independent census. Run from this directory using Python 3 and python-sat."""
import argparse
from collections import Counter
from itertools import combinations
from math import gcd

from pysat.solvers import Solver


def census():
    for m in range(4, 31):
        n = 2*m
        unseen = {s for s in combinations(range(1, m), 3) if gcd(m, *s) == 1}
        units = [u for u in range(1, n) if gcd(n, u) == 1]
        for rep in sorted(unseen):
            if rep not in unseen:
                continue
            orbit = {tuple(sorted(min(u*x % n, -u*x % n) for x in rep)) for u in units}
            assert orbit <= unseen and rep == min(orbit)
            unseen -= orbit
            yield n, rep, len(orbit)
        assert not unseen


def graph(n, s):
    jumps = {n//2, *s, *(-x % n for x in s)}
    return [{(i+x) % n for x in jumps} for i in range(n)]


def valid(adj, order):
    """Test that every a-to-b path closed by an edge is a clique."""
    n = len(adj)
    if sorted(order) != list(range(n)):
        return False
    bits = [sum(1 << v for v in row) for row in adj]
    down = [1 << v for v in range(n)]
    up = down.copy()
    for a in order:
        for b in adj[a]:
            if not (down[a] >> b & 1):
                down[b] |= down[a]
    for b in reversed(order):
        for a in adj[b]:
            if down[b] >> a & 1:
                up[a] |= up[b]
    for a in order:
        for b in adj[a]:
            if down[b] >> a & 1:
                interval = down[b] & up[a]
                # Every comparable intermediate must touch both endpoints.
                # Applying the same check at its own edge to b handles inner pairs.
                if (interval & ~(bits[a] | (1 << a)) or
                        interval & ~(bits[b] | (1 << b))):
                    return False
    return True


def wheels(adj):
    for ring in combinations(sorted(adj[0]), 5):
        r = set(ring)
        if all(len(adj[v] & r) == 2 for v in r):
            return ring
    return None


def squares(adj):
    # Store cycles modulo translation, start and reversal.
    n = len(adj)
    base = set()
    for a, c in combinations(adj[0], 2):
        for b in (adj[a] & adj[c]) - {0}:
            if c in adj[a] and b in adj[0]:
                continue
            base.add((0,a,b,c))
    out = set()
    for _,a,b,c in base:
        for t in range(n):
            p = [t,(a+t)%n,(b+t)%n,(c+t)%n]
            k = p.index(min(p))
            r = p[k:]+p[:k]
            out.add(min(tuple(r),(r[0],r[3],r[2],r[1])))
    return sorted(out)


def limited(solver, budget):
    if budget:
        solver.conf_budget(budget)
        return solver.solve_limited()
    return solver.solve()


def coloring(adj, k, cycles, budget):
    n = len(adj)
    def var(v, c):
        return 1 + v*k + c
    with Solver(name="cadical195") as sat:
        for v in range(n):
            sat.add_clause([var(v,c) for c in range(k)])
            for a,b in combinations(range(k), 2):
                sat.add_clause([-var(v,a),-var(v,b)])
            for w in adj[v]:
                if w > v:
                    for c in range(k):
                        sat.add_clause([-var(v,c),-var(w,c)])
        sat.add_clause([var(0,0)])
        if k == 3:
            sat.add_clause([var(min(adj[0]),1)])
        for cycle in cycles:
            for start in range(4):
                for step in [-1,1]:
                    sat.add_clause([-var(v,(start+step*i)%4) for i,v in enumerate(cycle)])
        if limited(sat,budget):
            pos = set(sat.get_model())
            return sorted(range(n), key=lambda v: next(c for c in range(k) if var(v,c) in pos))


def square_sat(adj, cycles, budget, factory=Solver):
    # Forbid any square except a balanced orientation. No acyclicity assumed.
    edges = {(v,w): i+1 for i,(v,w) in enumerate(
        (v,w) for v in range(len(adj)) for w in sorted(adj[v]) if w>v)}
    def arc(v,w):
        return edges[v,w] if v<w else -edges[w,v]
    with factory(name="cadical195") as sat:
        for w in adj[0]:
            sat.add_clause([arc(0,w)])
        for v,w in edges:
            for t in adj[v] & adj[w]:
                if t>w:
                    tri = [arc(v,w),arc(w,t),arc(t,v)]
                    sat.add_clause(tri)
                    sat.add_clause([-x for x in tri])
        for p in cycles:
            arcs = [arc(p[i-1],p[i]) for i in range(4)]
            for triple in combinations(arcs,3):
                sat.add_clause(triple)
                sat.add_clause([-x for x in triple])
        return limited(sat,budget)


def fast(n, s):
    adj = graph(n,s)
    ring = wheels(adj)
    if ring:
        return 'wheel', ring
    # Natural and modular orders, with ties broken by vertex index.
    for u in range(1,n):
        order = sorted(range(n),key=lambda v:u*v%n)
        if valid(adj,order):
            return 'order', order
    order = coloring(adj,3,[],1000)
    if order is not None:
        return 'order',order
    cycles = squares(adj)
    if square_sat(adj,cycles,2000) is False:
        return 'square-unsat', ()
    order = coloring(adj,4,cycles,2000)
    if order is not None:
        return 'order',order
    return 'open', ()


def run():
    parser = argparse.ArgumentParser()
    parser.add_argument('--first', type=int, default=8)
    parser.add_argument('--last', type=int, default=60)
    parser.add_argument('--output', default='first-pass.tsv')
    args = parser.parse_args()
    counts = Counter()
    with open(args.output,'w',buffering=1) as f:
        for n,s,size in census():
            if args.first <= n <= args.last:
                kind, witness = fast(n,s)
                if kind == 'order':
                    assert valid(graph(n,s),witness)
                row = [n,*s,size,kind,','.join(map(str,witness))]
                print(*row,file=f,sep='\t')
                counts[kind] += 1
    print(counts)


if __name__ == '__main__':
    run()
