"""Finite checks of the two infinite families, including the lower bound per m."""
from itertools import combinations
from math import gcd
from local import local
from verify import graph


def orbit_key(m, jumps):
    n = 2*m
    return min(tuple(sorted(min(u*j%n,-u*j%n) for j in jumps))
               for u in range(1,n) if gcd(u,n)==1)


def induced_wheel(adj, rim):
    vertices = (0,*rim)
    expected = {frozenset((0,v)) for v in rim}
    expected.update(frozenset((v,rim[i-1])) for i,v in enumerate(rim))
    return len(set(vertices))==6 and all(
        (b in adj[a]) == (frozenset((a,b)) in expected)
        for a,b in combinations(vertices,2))


def run():
    pairs = wheels = 0
    for m in range(7,61):
        seen = set()
        for d in range(2,(m-1)//3+1):
            jumps = (1,d,m-d)
            assert local(2*m,jumps)
            key = orbit_key(m,jumps)
            assert key not in seen
            seen.add(key)
        assert len(seen)==(m-1)//3-1
        pairs += len(seen)
        if m%2:
            adj = graph(2*m,(2,4,m-4))
            rim = (2,4,m,2*m-4,2*m-2)
            assert induced_wheel(adj,rim)
            assert not induced_wheel(adj,(4,2,*rim[2:]))
            wheels += 1
    print('B local UNSAT and distinct unit orbits', pairs, 'C induced wheels',wheels)


if __name__=='__main__':
    run()
