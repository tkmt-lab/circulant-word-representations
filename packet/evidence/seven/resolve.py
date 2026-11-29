"""Follow-up for orbits without a first-pass certificate."""
from itertools import combinations
import sys

from pysat.solvers import Solver
from verify import graph, squares, valid, limited


def exact(adj, budget, engine='cadical195', factory=Solver):
    n = len(adj)
    def reach(a,b):
        return 1+a*n+b
    with factory(name=engine) as sat:
        add = sat.add_clause
        for a in range(n):
            for b in range(a+1,n):
                add([-reach(a,b),-reach(b,a)])
                if b in adj[a]:
                    add([reach(a,b),reach(b,a)])
        for b in adj[0]:
            add([reach(0,b)])
        for u in range(n):
            for v in adj[u]:
                for s in range(n):
                    if s in (u,v):
                        continue
                    add([-reach(s,u),-reach(u,v),reach(s,v)])
                    if u not in adj[s] and s in adj[v]:
                        add([-reach(s,u),-reach(u,v)])
                    if s not in adj[v] and s in adj[u]:
                        add([-reach(u,s),-reach(s,v)])
                    if s not in adj[u] and s in adj[v]:
                        add([-reach(u,s),-reach(s,v)])
        for p in squares(adj):
            # At most two positive and at most two negative arcs.
            for triple in combinations(range(4),3):
                for d in [1,-1]:
                    add([-reach(p[i],p[(i+d)%4]) for i in triple])
        result = limited(sat,budget)
        if result is None:
            return 'open',()
        if not result:
            return 'reach-unsat',()
        pos = set(sat.get_model())
        # Topological sort using only the chosen arcs on original edges.
        todo = set(range(n))
        order = []
        while todo:
            v = next(v for v in sorted(todo) if not any(reach(w,v) in pos for w in todo & adj[v]))
            todo.remove(v)
            order.append(v)
        assert valid(adj,order)
        return 'order',order


def run():
    src,dst,budget = sys.argv[1:4]
    with open(dst,'w',buffering=1) as out:
        for line in open(src):
            fields = line.rstrip('\n').split('\t')
            if fields[5]=='open':
                n,*s = map(int,fields[:4])
                kind,w = exact(graph(n,s),int(budget))
                print(*fields[:5],kind,','.join(map(str,w)),sep='\t',file=out)


if __name__=='__main__':
    run()
