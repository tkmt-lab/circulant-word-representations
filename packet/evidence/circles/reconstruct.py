"""Enumerate cyclic images of two relations and measure their open band arcs."""
import csv
from collections import defaultdict
from fractions import Fraction as F
from functools import cache
from itertools import combinations, permutations, product
from math import comb, gcd
from pathlib import Path

OUT = Path(__file__).resolve().parent


def dot(a, b):
    return sum(x*y for x, y in zip(a, b, strict=True))


def cross(a, b):
    return tuple(a[(i+1) % 3]*b[(i+2) % 3] - a[(i+2) % 3]*b[(i+1) % 3]
                 for i in range(3))


@cache
def coeff(j, h):
    if abs(h) > j:
        return 0
    return (-1 if h % 2 else 1) * comb(2*j, j+h)


def weight(h):
    a, b, c = h
    x, y, z = (coeff(3, t) for t in h)
    return (coeff(4, a)*y*z + x*coeff(4, b)*z + x*y*coeff(4, c)
            - 10*x*y*z)


def relations():
    zero = (0, 0, 0)
    support = [h for h in product(range(-4, 5), repeat=3)
               if h > zero and weight(h)]
    yield 'support', combinations(support, 2)
    for h, radius in [((0, 0, 3), 3), ((0, 1, 2), 7), ((1, 1, 1), 9)]:
        box = product(range(-radius, radius+1), repeat=3)
        yield str(h), ((h, k) for k in box if k > zero)


def bezout(a, b):
    """Return a positive gcd and coefficients (for a,b not both zero)."""
    if b == 0:
        return abs(a), (1 if a > 0 else -1), 0
    g, s, t = bezout(b, a % b)
    return g, t, s - (a // b)*t


@cache
def complement(v):
    """Columns completing v to an integral basis of Z^3."""
    a, b, c = v
    if a == b == 0:
        return (1, 0, 0), (0, 1, 0)
    g, s, t = bezout(a, b)
    one, u, l = bezout(g, c)
    assert one == 1
    return (t, -s, 0), (-l*(a//g), -l*(b//g), u)


def lattice_keys():
    lattices = defaultdict(set)
    for source, pairs in relations():
        independent = 0
        for h, k in pairs:
            normal = cross(h, k)
            index = gcd(*normal)
            if not index:
                continue
            independent += 1
            order = sorted(range(3), key=lambda i: abs(normal[i]))
            signs = [(-1 if normal[i] < 0 else 1) for i in order]
            v = tuple(abs(normal[i])//index for i in order)
            h, k = [tuple(s*row[i] for s, i in zip(signs, order)) for row in (h, k)]
            B, C = complement(v)
            # Triangular row basis (f,b), (0,s) for the lattice in the quotient.
            f, p, q = bezout(dot(h, B), dot(k, B))
            assert abs(dot(cross(B, C), v)) == 1
            assert abs(dot(h, B)*dot(k, C) - dot(h, C)*dot(k, B)) == index
            s = index // f
            b = (p*dot(h, C) + q*dot(k, C)) % s
            lattices[v].add((f, b, s))
        print('independent pairs', source, independent)
    return lattices


def twists(v, lattice):
    f, b, s = lattice
    B, C = complement(v)
    index = f*s
    for j in range(s):
        for i in range(f):
            # In coordinates (B,C), y=j/s and f*x+b*y=i modulo f.
            X, Y = i*s-b*j, j*f
            common = gcd(index, X, Y)
            e = index // common
            z = tuple(((X*u + Y*l)//common) % e for u, l in zip(B, C))
            yield e, z


def simple(v, e, z):
    if any(n == 0 and 2*r % e == 0 for n, r in zip(v, z)):
        return False
    for i, j in combinations(range(3), 2):
        for s in (1, -1):
            if v[i] == s*v[j] and (z[i]-s*z[j]) % e == 0:
                return False
    return True


@cache
def stabilizer(v):
    return [(p, s) for p in permutations(range(3)) for s in product((-1, 1), repeat=3)
            if tuple(s[i]*v[p[i]] for i in range(3)) == v]


def standard(v, e, z):
    # The quotient forgets translations along v and the choice of generator.
    best = None
    for p, signs in stabilizer(v):
        r = tuple(s*z[i] for i, s in zip(p, signs))
        for unit in range(e):
            if gcd(unit, e) != 1:
                continue
            for t in range(e):
                candidate = tuple((unit*a+t*n) % e for a, n in zip(r, v))
                if best is None or candidate < best:
                    best = candidate
    return best


def representatives():
    lattices = lattice_keys()
    print('directions', len(lattices), 'row lattices', sum(map(len, lattices.values())))
    for v, kernels in sorted(lattices.items()):
        residues = {key for kernel in kernels for key in twists(v, kernel)}
        yield from ((v, e, z) for e, z in sorted({
            (e, standard(v, e, z)) for e, z in residues if simple(v, e, z)}))


LOW, HIGH = F(1, 4), F(3, 4)


def component(v, offsets):
    """Longest open arc as (width, left, right); right may exceed one."""
    cuts = set()
    for speed, phase in zip(v, offsets):
        if speed == 0:
            if not LOW < phase < HIGH:
                return F(0), None, None
            continue
        for edge in (LOW, HIGH):
            for k in range(speed):
                cuts.add(((edge + k - phase) / speed) % 1)
    cuts = sorted(cuts)
    best = F(0), None, None
    for left, right in zip(cuts, cuts[1:] + [1 + cuts[0]]):
        mid = (left + right)/2
        if right-left > best[0] and all(
                LOW < (n*mid+p) % 1 < HIGH for n, p in zip(v, offsets)):
            best = right-left, left, right
    return best


def main():
    with (OUT / 'representatives.tsv').open('w', newline='') as out:
        writer = csv.writer(out, delimiter='\t', lineterminator='\n')
        writer.writerow('v1 v2 v3 e z1 z2 z3 w floor_e_over_w widths_by_j j left right'.split())
        for v, e, z in representatives():
            arcs = [component(v, [F((j*r) % e, e) for r in z]) for j in range(e)]
            j = max(range(e), key=lambda i: arcs[i][0])
            w, left, right = arcs[j]
            writer.writerow([*v, e, *z, w, e//w if w else '',
                             ','.join(str(a[0]) for a in arcs),
                             j if w else '', left, right])


if __name__ == '__main__':
    main()
