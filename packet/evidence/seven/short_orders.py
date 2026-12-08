"""Exhaust the small orders used in the near-band proof by literal path enumeration."""
from itertools import combinations

for m, y in ((6, 2), (8, 2), (8, 6), (10, 2), (10, 8)):
    n = 2*m
    def phase(z):
        t = (m + 2*(m % 4 == 0))*z if y == 2 else 2*z + m*(z % 2)
        return t % (4*m)
    order = sorted(range(n), key=phase)
    def edge(i, j):
        return min(abs(i-j), n-abs(i-j)) in (1, m-1, y, m)
    def extend(path, tail):
        if len(path) >= 4 and edge(path[0], path[-1]):
            assert all(edge(i, j) for i, j in combinations(path, 2))
            yield len(path)
        for idx, v in enumerate(tail):
            if edge(path[-1], v):
                yield from extend(path+[v], tail[idx+1:])
    lengths = [k for idx, v in enumerate(order) for k in extend([v], order[idx+1:])]
    print(m, y, "four", lengths.count(4), "longer", sum(k > 4 for k in lengths), "PASS")
