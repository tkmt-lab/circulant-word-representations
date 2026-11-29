"""Orbit enumeration, exact DAG verifier and independent bounded-path DPLL."""
import csv
import sys
from collections import Counter
from itertools import combinations
from math import gcd

def neighbors(n, ds):
    steps = {s % n for d in ds for s in (d,-d)}
    return [{(i+s)%n for s in steps} for i in range(n)]

def order_height(n,k):
    return sorted(range(n), key=lambda x:(k*x%n,x))

def order_ok(adj, order):
    n = len(order)
    rank = {v:i for i,v in enumerate(order)}
    assert set(rank)==set(range(n)) and len(order)==n
    out = [[w for w in row if rank[w]>rank[v]] for v,row in enumerate(adj)]
    allowed = [(1<<v) | sum(1<<w for w in row) for v,row in enumerate(out)]
    above = [1<<v for v in range(n)]
    below = above.copy()
    for v in reversed(order):
        for w in out[v]:
            above[v] |= above[w]
    for v in order:
        for w in out[v]:
            below[w] |= below[v]
    for u in order:
        for v in out[u]:
            interval = above[u] & below[v]
            nodes = interval
            while nodes:
                bit = nodes & -nodes
                x = bit.bit_length()-1
                if above[x] & interval & ~allowed[x]:
                    return False
                nodes ^= bit
    return True

def constraints(adj,bound):
    edges = {(a,b):i+1 for i,(a,b) in enumerate(
        (a,b) for a,row in enumerate(adj) for b in sorted(row) if a<b)}
    def arc(a,b):
        return edges[a,b] if a<b else -edges[b,a]
    rules = set()
    def forbid(seq):
        clause = tuple(sorted(-arc(a,b) for a,b in zip(seq,seq[1:])))
        rules.add(clause)
        rules.add(tuple(sorted(-v for v in clause)))
    def walk(path,clique):
        u = path[-1]
        if len(path)>=3 and u in adj[path[0]] and path[0]<u:
            forbid(path+[path[0]])
            if not clique:
                forbid(path)
        if len(path)<=bound:
            for v in adj[u].difference(path):
                walk(path+[v],clique and all(a in adj[v] for a in path))
    for s in range(len(adj)):
        walk([s],True)
    rules.update((arc(0,b),) for b in adj[0])
    return edges,sorted(rules)

def solve(clauses,assign):
    while True:
        reduced = []
        forced = set()
        for clause in clauses:
            if any(lit in assign for lit in clause):
                continue
            rem = [lit for lit in clause if -lit not in assign]
            if not rem:
                return None
            if len(rem)==1:
                forced.add(rem[0])
            reduced.append(rem)
        if any(-v in forced for v in forced):
            return None
        if not reduced:
            return assign
        clauses = reduced
        if not forced:
            break
        assign = assign | forced
    k = min(map(len,clauses))
    scores = Counter(v for c in clauses if len(c)==k for v in c)
    lit = scores.most_common(1)[0][0]
    for v in (lit,-lit):
        sol = solve(clauses,assign | {v})
        if sol is not None:
            return sol
    return None

def general(adj):
    for bound in range(3,len(adj)):
        edges,rules = constraints(adj,bound)
        model = solve(rules,set())
        if model is None:
            return 'unsat',bound
        incoming = [set() for _ in adj]
        for (a,b),i in edges.items():
            if i not in model:
                a,b=b,a
            incoming[b].add(a)
        order = []
        remaining = set(range(len(adj)))
        while remaining:
            src = next((v for v in sorted(remaining) if not incoming[v]&remaining),None)
            if src is None:
                break
            order.append(src)
            remaining.remove(src)
        if not remaining and order_ok(adj,order):
            return 'order',' '.join(map(str,order))
    raise AssertionError('exhaustive search returned no verdict')

def reps(n):
    units = [u for u in range(1,n//2+1) if gcd(u,n)==1]
    seen = set()
    for ds in combinations(range(1,(n+1)//2),3):
        if ds in seen or gcd(n,*ds)!=1:
            continue
        orbit = {tuple(sorted(min(u*d%n,-u*d%n) for d in ds)) for u in units}
        seen.update(orbit)
        yield ds,len(orbit)

def classify(n,ds):
    for k in range(1,n//2+1):
        if all(n<4*(k*d%n)<3*n for d in ds):
            return 'band',k
    adj = neighbors(n,ds)
    for k in range(n):
        if order_ok(adj,order_height(n,k)):
            return 'height',k
    return general(adj)

def run(last):
    writer = csv.writer(sys.stdout,lineterminator='\n')
    writer.writerow(['n','a','b','c','orbit_size','result','witness_or_bound'])
    for n in range(7,last+1):
        for ds,size in reps(n):
            kind,witness = classify(n,ds)
            writer.writerow([n,*ds,size,kind,witness])
        sys.stdout.flush()

if __name__=='__main__':
    run(int(sys.argv[1]))
