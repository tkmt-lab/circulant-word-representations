"""Check finite outputs by Burnside, DAG intervals, and cycle ascent counts."""
from collections import Counter
from itertools import groupby
from math import comb,gcd
import csv
from finite import neighbors,order_height,order_ok

def orbit_counts(last):
    connected={}
    triples={}
    for n in range(1,last+1):
        m=(n-1)//2
        fixed=[]
        for u in range(n):
            if gcd(u,n)!=1:
                continue
            todo=set(range(1,m+1))
            cycles=Counter()
            while todo:
                d=next(iter(todo))
                size=0
                while d in todo:
                    todo.remove(d)
                    size+=1
                    d=min(d*u%n,-d*u%n)
                cycles[size]+=1
            fixed.append(comb(cycles[1],3)+cycles[1]*cycles[2]+cycles[3])
        total,rem=divmod(sum(fixed),len(fixed))
        assert rem==0
        proper=[i for i in connected if n%i==0]
        connected[n]=total-sum(connected[i] for i in proper)
        triples[n]=comb(m,3)-sum(triples[i] for i in proper)
    return connected,triples

def cycle_search(adj,bound):
    # A nonclique cycle must have >=2 rises and >=2 falls. A clique
    # cycle must have >=1 of each. Any violation forbids the orientation.
    edges=[(a,b) for a,row in enumerate(adj) for b in sorted(row) if a<b]
    bit={edge:1<<i for i,edge in enumerate(edges)}
    tests=[]
    def extend(path):
        s,v=path[0],path[-1]
        if len(path)>=3 and s in adj[v] and path[1]<v:
            forward=back=0
            for a,b in zip(path,path[1:]+[s]):
                if a<b:
                    forward |= bit[a,b]
                else:
                    back |= bit[b,a]
            clique=all(b in adj[a] for i,a in enumerate(path) for b in path[i+1:])
            tests.append((forward,back,1 if clique else 2))
        if len(path)<=bound:
            for w in adj[v]:
                if w>s and w not in path:
                    extend(path+[w])
    for a in range(len(adj)):
        extend([a])
    allbits=(1<<len(edges))-1
    nodes=0
    def search(up,down):
        nonlocal nodes
        nodes+=1
        while True:
            must_up=must_down=0
            unknown=allbits^(up|down)
            for p,q,needed in tests:
                for ahead,behind in ((p,q),(q,p)):
                    possible=(ahead&~down)|(behind&~up)
                    avail=possible.bit_count()
                    if avail<needed:
                        return False
                    if avail==needed:
                        must_up |= ahead&unknown
                        must_down |= behind&unknown
            if must_up&must_down:
                return False
            if not (must_up|must_down):
                break
            up |= must_up
            down |= must_down
        if not unknown:
            return True
        b=unknown & -unknown
        return search(up|b,down) or search(up,down|b)
    sat=search(sum(bit[0,b] for b in adj[0]),0)
    return sat,nodes,len(tests)

def check():
    square=[{1,3},{0,2},{1,3},{0,2}]
    assert not order_ok(square,range(4))
    assert order_ok(square,[0,2,1,3])
    assert cycle_search(square,3)[0]
    rows=list(csv.DictReader(open('orbits.csv')))
    last=max(int(r['n']) for r in rows)
    counts,triples=orbit_counts(last)
    grouped={k:list(rs) for k,rs in groupby(rows,key=lambda r:int(r['n']))}
    for n in range(1,last+1):
        chunk=grouped.get(n,[])
        assert len(chunk)==counts[n]
        assert sum(int(r['orbit_size']) for r in chunk)==triples[n]
        units=[i for i in range(n) if gcd(i,n)==1]
        seen=set()
        for r in chunk:
            ds=tuple(int(r[c]) for c in 'abc')
            orbit={tuple(sorted(min(u*d%n,-u*d%n) for d in ds)) for u in units}
            assert ds==min(orbit) and ds not in seen and gcd(n,*ds)==1
            assert len(orbit)==int(r['orbit_size']) and 0<ds[0]<ds[1]<ds[2] and 2*ds[2]<n
            seen.add(ds)
            adj=neighbors(n,ds)
            w=r['witness_or_bound']
            if r['result']=='unsat':
                sat,nodes,cycles=cycle_search(adj,int(w))
                assert not sat
                print('UNSAT',n,ds,'depth bound',w,'cycles',cycles,'search nodes',nodes)
            else:
                order=list(map(int,w.split())) if r['result']=='order' else order_height(n,int(w))
                assert order_ok(adj,order)
    print('checked all',len(rows),'orbits through',last)

if __name__=='__main__':
    check()
