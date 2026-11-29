"""Project the balanced-square condition to neighboring cyclic K4 orders."""
from functools import lru_cache
from itertools import combinations, permutations
from pysat.solvers import Solver
from verify import graph


def norm(seq):
    i = seq.index(min(seq))
    return tuple(seq[i:]+seq[:i])


STATES = sorted({norm(list(p)) for p in permutations(range(4))})


@lru_cache(None)
def transitions(q, edges):
    n = max(max(e) for e in edges)+1
    adj = [set() for _ in range(n)]
    for a,b in edges:
        adj[a].add(b)
        adj[b].add(a)
    constraints = set()
    for u in range(n):
        for a,c in combinations(adj[u],2):
            for b in (adj[a] & adj[c])-{u}:
                if b not in adj[u] or c not in adj[a]:
                    if u == min(u,a,b,c):
                        constraints.add((u,a,b,c))
    allowed = set()
    for perm in permutations(range(1,n)):
        order = (0,*perm)
        rank = [order.index(i) for i in range(n)]
        if any(sum((rank[a]<rank[b],rank[b]<rank[c],rank[c]<rank[d],rank[d]<rank[a]))!=2
               for a,b,c,d in constraints):
            continue
        left = norm(sorted(range(4),key=rank.__getitem__))
        right = norm(sorted(range(4),key=lambda i:rank[q[i]]))
        allowed.add((STATES.index(left),STATES.index(right)))
    return allowed


def local(n,s, factory=Solver):
    m = n//2
    pairs = [(a,b) for a,b in combinations(s,2) if a+b==m]
    if not pairs:
        return False
    (d,f), = pairs
    x, = set(s)-{d,f}
    adj = graph(n,s)
    left = (0,m,d,m+d)
    with factory(name='glucose4') as sat:
        def var(i,k):
            return i*6+k+1
        for i in range(n):
            sat.add_clause([var(i,k) for k in range(6)])
        for h in (m,d,x):
            right = tuple((v+h)%n for v in left)
            vertices = list(dict.fromkeys(left+right))
            q = tuple(vertices.index(v) for v in right)
            edges = tuple((a,b) for a,b in combinations(range(len(vertices)),2)
                          if vertices[b] in adj[vertices[a]])
            allowed = transitions(q,edges)
            for i in range(n):
                j = (i+h)%n
                for a in range(6):
                    for b in range(6):
                        if (a,b) not in allowed:
                            sat.add_clause([-var(i,a),-var(j,b)])
        return not sat.solve()


if __name__=='__main__':
    import sys
    src,dst = sys.argv[1:]
    with open(dst,'w',buffering=1) as out:
        for line in open(src):
            fields = line.rstrip('\n').split('\t')
            if fields[5]=='open':
                n,*s = map(int,fields[:4])
                if local(n,s):
                    print(*fields[:5],'local-unsat','',sep='\t',file=out)
