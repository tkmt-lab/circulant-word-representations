from itertools import combinations, permutations
from fibres import fibre

def jumps(n, triple):
    return (*triple, n // 2)

STATES = [(0,*p) for p in permutations((1,2,3))]


def circular_state(block, rank):
    order = sorted(range(4),key=lambda i:rank[block[i]])
    j = order.index(0)
    return STATES.index(tuple(order[j:]+order[:j]))


def compatible(n,ds,left,right):
    # Try every circular order of the union. Discard only orders whose
    # circular traversal of a nonclique 4-cycle gives an increasing shortcut.
    vertices = sorted(set(left+right))
    adj = set(ds) | {n-i for i in ds}
    def edge(i,j):
        return (i-j)%n in adj
    cycles = []
    for four in combinations(vertices,4):
        if all(edge(i,j) for i,j in combinations(four,2)):
            continue
        for rest in permutations(four[1:]):
            a,b,c,d = (four[0],*rest)
            if b<d and edge(a,b) and edge(b,c) and edge(c,d) and edge(d,a):
                cycles.append((a,b,c,d))
    allowed = set()
    for rest in permutations(vertices[1:]):
        seq = (vertices[0],*rest)
        rank = dict(zip(seq,range(len(seq))))
        s,t = circular_state(left,rank),circular_state(right,rank)
        if (s,t) in allowed:
            continue
        for cycle in cycles:
            a,b,c,d = (rank[v] for v in cycle)
            if (a>b)+(b>c)+(c>d)+(d>a) != 2:
                break
        else:
            allowed.add((s,t))
    return allowed


def fibre_formula(n,t):
    d,x = fibre(n,t)
    m = n//2
    left = [0,m,d,d+m]
    def var(i,s):
        return 1+6*i+s
    clauses = [[var(i,s) for s in range(6)] for i in range(n)]
    for step in (m,d,x):
        right = [(v+step)%n for v in left]
        allowed = compatible(n,jumps(n,t),left,right)
        for i in range(n):
            for s in range(6):
                for z in range(6):
                    if (s,z) not in allowed:
                        clauses.append([-var(i,s),-var((i+step)%n,z)])
    return clauses


