"""Check the seven tests against the independent degree-seven census."""
from collections import Counter
from itertools import combinations
from math import gcd
from pathlib import Path


def fold(value, modulus):
    return min(value % modulus, -value % modulus)


def decision(n, jumps, negative):
    m = n // 2
    pair = next((p for p in combinations(jumps, 2) if sum(p) == m), None)
    if pair is None:
        if n not in negative:
            return 1, True
        orbit = (tuple(sorted(fold(u * j, n) for j in jumps))
                 for u in range(1, n) if gcd(u, n) == 1)
        return 1, min(orbit) not in negative[n]
    a = min(pair)
    x, = set(jumps).difference(pair)
    if m % 2 and x % 2 == 0:
        if gcd(x, m) == 1:
            d = fold(a * pow(x, -1, m), m)
            return 2, m == 5 or d != 2
        return 3, True
    g = gcd(x, n)
    if m % 2 == 0 and g > 1:
        passes = (2*x == m or x % m in (2*a % m, -2*a % m)
                  or 3*a == m or (n // g) % 2 == 1)
        return 5, passes and (m, a, x) != (6, 1, 4)
    if m % 2 == 0:
        return 4, 3*a == m
    return (6 if g == 1 else 7), 3*a == m


def check():
    here = Path(__file__).resolve().parent
    negative = {}
    for line in (here / "cover" / "reference.txt").read_text().splitlines():
        if line.startswith("residual "):
            n, *jumps = map(int, line.split()[1:])
            negative.setdefault(n, set()).add(tuple(jumps))
    counts = Counter()
    images = 0
    for row in (here / "census.tsv").read_text().splitlines():
        n, a, b, c, size, method, witness = row.split("\t")
        n, a, b, c = map(int, (n, a, b, c))
        jumps = (a, b, c)
        cell, yes = decision(n, jumps, negative)
        assert yes == (method == "order"), (n, jumps)
        counts[cell, yes] += 1
        orbit = set()
        for u in range(1, n):
            if gcd(u, n) == 1:
                image = tuple(sorted(fold(u * j, n) for j in jumps))
                assert decision(n, image, negative) == (cell, yes), (n, image)
                orbit.add(image)
                images += 1
        assert len(orbit) == int(size)
    for cell in range(1, 8):
        print(cell, counts[cell, True], counts[cell, False])
    print("unit images", images)


if __name__ == "__main__":
    check()
