"""Relations forced by failure of a band or of a rank-two neighbourhood."""
from itertools import product, combinations_with_replacement
from math import gcd, lcm, prod, isqrt
from fractions import Fraction as F

def roots():
    p = (4,6,4)
    A = {i:sum(p[t]*p[t+i] for t in range(3) if 0<=t+i<3) for i in range(-4,5)}
    for v in combinations_with_replacement(range(4),3):
        C = sum((A[x-1]+A[x+1])*prod(A[y] for j,y in enumerate(v) if j!=i)
                for i,x in enumerate(v))-4*prod(A[x] for x in v)
        if not any(v):
            assert C>0
            continue
        C *= (-1)**sum(v)
        if C:
            yield v,F(int(C>0),2)

def bez(a,b):
    if b==0:
        return (1 if a>=0 else -1),0
    x,y=bez(b,a%b)
    return y,x-(a//b)*y

def eliminate(v):
    # Column operations give v*T=(g,0,...,0).
    d=len(v)
    cols=[[int(j==i) for j in range(d)] for i in range(d)]
    a=v[0]
    for i,b in enumerate(v[1:],1):
        g=gcd(a,b)
        if g==0:
            continue
        x,y=bez(a,b)
        first,other=cols[0],cols[i]
        cols[0]=[x*u+y*w for u,w in zip(first,other)]
        cols[i]=[(-b//g)*u+(a//g)*w for u,w in zip(first,other)]
        a=g
    return a,cols

def planes():
    for v,offset in roots():
        g,T=eliminate(v)
        for j in range(g):
            q=(offset+j)/g
            c=[x*q%1 for x in T[0]]
            B=list(zip(*T[1:]))
            h=lcm(2,*(x.denominator for x in c))
            C=[int(x*h) for x in c]
            rows=[(*row,x) for row,x in zip(B,C)]
            if any(not any(row[:2]) and 2*row[2]%h==0 for row in rows):
                continue
            if any(all(a[i]==sign*b[i] for i in (0,1)) and 2*(a[2]-sign*b[2])%h==0
                   for i,a in enumerate(rows) for b in rows[:i] for sign in (-1,1)):
                continue
            yield h,rows

def patch(h,rows):
    # Exact grid search. Constants never move. Maximise an inscribed square.
    D=lcm(48,h)
    best=F(0)
    for u in range(1,h,2):
        if gcd(u,h)!=1:
            continue
        for p,q in product(range(D),repeat=2):
            margin=D
            for a,b,c in rows:
                z=(a*p+b*q+c*u*(D//h))%D
                slack=4*min(z,D-z)-D
                if (a,b)==(0,0):
                    if slack<0:
                        margin=0
                        break
                else:
                    margin=min(margin,slack//(abs(a)+abs(b)))
            if margin>best:
                best=margin
    if best<=0:
        raise ValueError((h,rows))
    # Every coordinate moves by at most r in the selected lift.
    return F(best,4*D)

def lines():
    for h,rows in planes():
        r=patch(h,rows)
        limit=int(1/r)
        for a in range(limit+1):
            for b in range(-limit,limit+1):
                if a==0 and b<=0 or gcd(a,b)!=1:
                    continue
                norm=a*a+b*b
                if norm>limit**2 and F(norm)>1/r**2:
                    continue
                x,y=bez(a,b)
                # a*y1+b*y2 has denominator dividing h*j for some j with j*|v| <= 1/r.
                ds=set()
                for j in range(1,limit+1):
                    if j*j*norm*r*r>1:
                        break
                    for k in range(h*j):
                        ds.add(F(k,h*j))
                for q in ds:
                    H=lcm(h,q.denominator)
                    A=[-s*b+t*a for s,t,c in rows]
                    C=[int(H*((s*x+t*y)*q+F(c,h)))%H for s,t,c in rows]
                    yield H,A,C

def unique_lines():
    seen=set()
    for h,A,C in lines():
        rows=tuple(sorted((a,c) if a>0 else (-a,-c%h) if a<0 else (0,min(c,-c%h))
                          for a,c in zip(A,C)))
        if any(a==0 and 2*c%h==0 for a,c in rows):
            continue
        if any(a==b and (2*(c-e)%h==0 or a==0 and 2*(c+e)%h==0)
               for i,(a,c) in enumerate(rows) for b,e in rows[:i]):
            continue
        key=(h,rows)
        if key in seen:
            continue
        for u in range(1,h,2):
            if gcd(u,h)!=1:
                continue
            for k in range(h):
                seen.add((h,tuple(sorted((a,(c*u+a*k)%h if a else min(c*u%h,-c*u%h))
                                         for a,c in rows))))
        yield key
