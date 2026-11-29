from itertools import combinations

def graph(n, ds):
    signed={t%n for d in ds for t in (d,-d)}
    return [(a,b) for a,b in combinations(range(n),2) if (b-a)%n in signed]


def check_order(n, es, order):
    # Reachability by Floyd-Warshall; on a path with adjacent endpoints,
    # its internal vertices must be neighbors of both endpoints.
    assert set(order)==set(range(n)) and len(order)==n
    adj=[set() for _ in order]
    reach=[set() for _ in order]
    for a,b in es:
        adj[a].add(b)
        adj[b].add(a)
        if order.index(a)>order.index(b): a,b=b,a
        reach[a].add(b)
    for k in range(n):
        for a in range(n):
            if k in reach[a]:
                reach[a].update(reach[k])
    for a in range(n):
        assert a not in reach[a]
        for b in adj[a] & reach[a]:
            for k in reach[a]-{b}:
                if b in reach[k]:
                    assert k in adj[a] and k in adj[b]
