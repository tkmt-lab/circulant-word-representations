from itertools import combinations, permutations
from math import factorial

def circulant(n, jumps):
    residues = {sign * j % n for j in jumps for sign in (1, -1)}
    return ["".join("1" if (v - u) % n in residues else "0" for v in range(n))
            for u in range(n)]


def bad_subsets(rows):
    return [s for k in range(4, len(rows) + 1) for s in combinations(range(len(rows)), k)
            if any(rows[u][v] == "0" for u, v in combinations(s, 2))]


def shortcut(rows, order, subsets):
    rank = {v: i for i, v in enumerate(order)}
    for subset in subsets:
        sequence = sorted(subset, key=rank.__getitem__)
        if rows[sequence[0]][sequence[-1]] == "1" and all(
                rows[u][v] == "1" for u, v in zip(sequence, sequence[1:])):
            return sequence
    return None


def scan_orders(rows, subsets):
    for count, order in enumerate(permutations(range(len(rows))), 1):
        if shortcut(rows, order, subsets) is None:
            return count, order
    return factorial(len(rows)), None


def compare_pairs(rows, host, image):
    if len(set(image)) != len(rows) or any(not 0 <= x < len(host) for x in image):
        raise ValueError("invalid injection")
    return [[u, v, image[u], image[v], int(rows[u][v]), int(host[image[u]][image[v]])]
            for u, v in combinations(range(len(rows)), 2)]
