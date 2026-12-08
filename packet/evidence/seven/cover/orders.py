"""Construct multiplier orders and test arbitrary orders on original vertices."""
from itertools import combinations
from math import gcd


def representatives(n):
    m = n // 2
    units = [u for u in range(1, m + 1, 2) if gcd(u, n) == 1]
    seen = set()
    for triple in combinations(range(1, m), 3):
        if triple in seen or gcd(m, *triple) != 1:
            continue
        if any(x + y == m for x, y in combinations(triple, 2)):
            continue
        for u in units:
            seen.add(tuple(sorted(min(u*x % n, -u*x % n) for x in triple)))
        yield triple


def steps(n, triple):
    return {s % n for x in (*triple, n//2) for s in (x, -x)}


def mult(n, k):
    return sorted(range(n), key=lambda v: (k*v % n, v))


def band(n, triple):
    return next((k for k in range(1, n, 2)
                 if all(n < 4*(k*s % n) < 3*n for s in triple)), None)


def cyclic_order_ok(n, triple, k):
    """Both arcs to a nonneighbor must never fit in one turn of the circle."""
    offsets = steps(n, triple)
    weight = [k*x % n for x in range(n)]
    if any(weight[d] == 0 for d in offsets):
        return False
    reached = {0}
    stack = [0]
    while stack:
        x = stack.pop()
        for d in offsets:
            y = (x+d) % n
            if y not in reached and weight[x] < weight[y]:
                reached.add(y)
                stack.append(y)
    return all(x == 0 or x in offsets or -x % n not in reached for x in reached)


def construct(n, triple):
    """Return (odd multiplier, order) for a positive input, and None otherwise."""
    k = band(n, triple)
    if k is None:
        for j in range(1, n, 2):
            if all(8*min(j*s % n, -j*s % n) >= n for s in triple):
                if cyclic_order_ok(n, triple, j):
                    k = j
                    break
    return None if k is None else (k, mult(n, k))


def shortcut(n, triple, order):
    """Independent DAG check. Test pairs that can occur together on one path."""
    if sorted(order) != list(range(n)):
        raise ValueError("order must be a permutation")
    offsets = steps(n, triple)
    rank = {x:i for i,x in enumerate(order)}
    out = [[(x+d) % n for d in offsets if rank[x] < rank[(x+d) % n]]
           for x in range(n)]
    reach = [0]*n
    for x in reversed(order):
        for y in out[x]:
            reach[x] |= (1 << y) | reach[y]
    for x in order:
        for z in out[x]:
            interior = [v for v in order if reach[x] >> v & 1 and reach[v] >> z & 1]
            for i,v in enumerate(interior):
                if (z-v) % n not in offsets or (v-x) % n not in offsets:
                    return True
                for w in interior[i+1:]:
                    if reach[v] >> w & 1 and (w-v) % n not in offsets:
                        return True
    return False
