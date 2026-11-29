"""Assemble passes and audit all rows. Negative CNFs get freshly checked RUP proofs."""
import argparse
from collections import Counter, deque
from itertools import combinations
from pathlib import Path

from pysat.solvers import Solver
from local import local
from resolve import exact
from verify import census, graph, square_sat, squares


class ProofSolver:
    def __init__(self, **unused):
        self.prover = Solver(name='glucose4',with_proof=True)
        self.checker = Solver(name='minisat22')
        self.steps = 0

    def __enter__(self):
        return self

    def __exit__(self,*exc):
        self.prover.delete()
        self.checker.delete()

    def add_clause(self,clause):
        self.prover.add_clause(clause)
        self.checker.add_clause(clause)

    def rup(self,clause):
        consistent,_ = self.checker.propagate(assumptions=[-v for v in clause])
        if consistent:
            raise ValueError('RUP check failed')
        self.checker.add_clause(clause)
        self.steps += 1

    def solve(self):
        if self.prover.solve():
            raise ValueError('expected refutation')
        for line in self.prover.get_proof():
            if line.startswith('d '):
                continue
            *lits,zero = map(int,line.split())
            assert zero == 0
            self.rup(lits)
        self.rup([])
        return False


def audit_order(adj,order):
    n = len(adj)
    assert sorted(order) == list(range(n))
    rank = {v:i for i,v in enumerate(order)}
    reached = []
    for start in range(n):
        seen = {start}
        queue = deque(seen)
        while queue:
            v = queue.popleft()
            for w in adj[v]-seen:
                if rank[v]<rank[w]:
                    seen.add(w)
                    queue.append(w)
        reached.append(seen)
    for a in range(n):
        for b in adj[a] & reached[a]:
            inside = {v for v in reached[a] if b in reached[v]}
            for v in inside:
                assert not ((reached[v] & inside) - adj[v] - {v})


def assemble(paths, out):
    rows = {}
    for path in paths:
        for line in Path(path).read_text().splitlines():
            n,a,b,c,size,kind,w = line.split('\t')
            key = tuple(map(int,(n,a,b,c)))
            if key in rows:
                old = rows[key]
                assert size==old[0]
                if old[1] != 'open':
                    assert kind.endswith('unsat') and old[1].endswith('unsat')
            rows[key] = (size,kind,w)
    with open(out,'w') as f:
        for key,values in sorted(rows.items()):
            print(*key,*values,sep='\t',file=f)


def audit(path):
    lines = Path(path).read_text().splitlines()
    counts = Counter()
    total = 0
    steps = 0
    for (n,s,size),line in zip(census(),lines,strict=True):
        *ids,kind,w = line.split('\t')
        assert list(map(int,ids)) == [n,*s,size]
        adj = graph(n,s)
        witness = [int(v) for v in w.split(',') if v]
        if kind=='order':
            audit_order(adj,witness)
        elif kind=='wheel':
            r = set(witness)
            assert len(r)==5 and r <= adj[0] and all(len(r & adj[v])==2 for v in r)
        else:
            p = ProofSolver()
            def factory(**unused):
                return p
            if kind=='local-unsat':
                assert local(n,s,factory)
            elif kind=='square-unsat':
                assert square_sat(adj,squares(adj),0,factory) is False
            elif kind=='reach-unsat':
                assert exact(adj,0,factory=factory)[0]=='reach-unsat'
            else:
                raise ValueError(kind)
            steps += p.steps
        counts[kind] += 1
        total += size
    print('raw',total,'orbits',len(lines),'methods',dict(counts),'checked RUP additions (including final checks)',steps)


if __name__=='__main__':
    parser = argparse.ArgumentParser()
    parser.add_argument('table')
    parser.add_argument('--assemble',nargs='+')
    args = parser.parse_args()
    if args.assemble:
        assemble(args.assemble,args.table)
    audit(args.table)
