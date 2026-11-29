

def formula(n, es):
    # R(i,j) is strict reachability, with closure forced along oriented edges.
    r = lambda i,j: 1+i*n+j
    cs = [[-r(i,i)] for i in range(n)]
    adj = set(es) | {(j,i) for i,j in es}
    for i,j in sorted(adj):
        if i<j:
            cs.append([r(i,j),r(j,i)])
        for s in range(n):
            cs.append([-r(s,i),-r(i,j),r(s,j)])
            if (s,i) not in adj or (s,j) not in adj:
                # i->...->s->...->j when ij is an edge requires both chords.
                if s not in (i,j):
                    cs.append([-r(i,s),-r(s,j)])
    return cs


def rup(cs, raw):
    clauses=dict(enumerate(cs,1))
    empty=False
    for line in raw.decode("ascii").splitlines():
        words=line.split()
        if words[1]=='d':
            for key in map(int,words[2:-1]):
                del clauses[key]
            continue
        key,*ls=map(int,words)
        split=ls.index(0)
        c,hints=ls[:split],ls[split+1:-1]
        assert ls[-1]==0 and key not in clauses
        unit={-l for l in c}
        conflict=False
        for h in hints:
            prior=clauses[h]
            assert not any(l in unit for l in prior)
            rest=[l for l in prior if -l not in unit]
            if not rest:
                conflict=True
                break
            assert len(rest)==1
            unit.add(rest[0])
        assert conflict
        clauses[key]=c
        empty |= not c
    assert empty
