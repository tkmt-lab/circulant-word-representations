"""Enumerate superlattices in Hermite normal form; measure bands on integer cells."""
from collections import defaultdict
from functools import cache
from fractions import Fraction
from itertools import combinations, permutations, product
from math import comb, gcd, lcm
import csv
import sys

def dot(a,b):
    return sum(i*j for i,j in zip(a,b))

def cross(a,b):
    x,y,z=a
    i,j,k=b
    return (y*k-z*j,z*i-x*k,x*j-y*i)

@cache
def bezout(a,b):
    if b==0:
        return a,1,0
    g,x,y=bezout(b,a%b)
    return g,y,x-(a//b)*y

def basis(v):
    a,b,c=v
    if a==b==0:
        return (1,0,0),(0,1,0),(0,0,1)
    g,x,y=bezout(a,b)
    one,t,s=bezout(g,c)
    assert one==1
    p=(b//g,-a//g,0)
    q=(c*x,c*y,-g)
    u=(t*x,t*y,s)
    assert cross(p,q)==v and dot(v,u)==1
    return p,q,u

def B(j,h):
    if abs(h)>j:
        return 0
    return (-1 if h%2 else 1)*comb(2*j,j+h)

def weight(h):
    a,b,c=h
    return (B(4,a)*B(3,b)*B(3,c)+B(3,a)*B(4,b)*B(3,c)
            +B(3,a)*B(3,b)*B(4,c)-10*B(3,a)*B(3,b)*B(3,c))

def support():
    return [h for h in product(range(-4,5),repeat=3) if h>(0,0,0) and weight(h)]

@cache
def divisors(s):
    return [i for i in range(1,s+1) if s%i==0]

@cache
def units(e):
    return tuple(i for i in range(e) if gcd(i,e)==1)

def row_pairs():
    yield from combinations(support(),2)
    for h,r in [((0,0,3),3),((0,1,2),7),((1,1,1),9)]:
        for k in product(range(-r,r+1),repeat=3):
            if k>(0,0,0):
                yield h,k

@cache
def normal_form(normal):
    perm=sorted(range(3),key=lambda i:abs(normal[i]))
    return tuple(perm),tuple(-1 if normal[i]<0 else 1 for i in perm)

def transform(x,op):
    perm,sign=op
    return tuple(x[i]*s for i,s in zip(perm,sign))

@cache
def plane_frame(v):
    p,q,u=basis(v)
    return p,q,cross(q,u),cross(u,p)

def candidate_lattices():
    found=defaultdict(set)
    for h,k in row_pairs():
        normal=cross(h,k)
        s=gcd(*normal)
        if not s:
            continue
        op=normal_form(normal)
        v=tuple(i//s for i in transform(normal,op))
        h,k=transform(h,op),transform(k,op)
        p,q,P,Q=plane_frame(v)
        x,y=dot(h,P),dot(h,Q)
        X,Y=dot(k,P),dot(k,Q)
        assert abs(x*Y-X*y)==s
        # Every intermediate rank-two lattice has unique basis (a,0),(b,c).
        for c in divisors(gcd(y,Y)):
            for a in divisors(s//c):
                for b in range(a):
                    if gcd(a,b,c)==1 and (x-b*(y//c))%a==0 and (X-b*(Y//c))%a==0:
                        found[v].add((a,b,c))
    return found

@cache
def stabilizer(v):
    return [(perm,sgn) for perm in permutations(range(3))
            for sgn in product((-1,1),repeat=3)
            if transform(v,(perm,sgn)) in (v,tuple(-i for i in v))]

def label(v,a,b,c):
    e=a*c
    A,B0=next((i,j) for i in range(e) if a*i%e==0 for j in range(e)
              if (b*i+c*j)%e==0 and gcd(e,i,j)==1)
    p,q,P,Q=plane_frame(v)
    z=tuple((A*i+B0*j)%e for i,j in zip(P,Q))
    orbit=[]
    for op in stabilizer(v):
        t=transform(z,op)
        x,y=dot(p,t),dot(q,t)
        for u in units(e):
            orbit.append((u*x%e,u*y%e))
    A,B0=min(orbit)
    return e,tuple((A*i+B0*j)%e for i,j in zip(P,Q))

def simple_possible(v,z,e):
    steps=[(s*i,s*j%e) for i,j in zip(v,z) for s in (-1,1)]
    return (0,0) not in steps and len(set(steps))==6

def width(v,z,e):
    # Midpoints select open cells. Adjacent good cells can merge only
    # across a strictly admissible boundary; endpoints are tested separately.
    D=4*e*lcm(*(i for i in v if i))
    best=0
    for j in range(e):
        ends={0,D}
        for a,b in zip(v,z):
            if not a:
                continue
            for side in (1,3):
                start=(side*D//4-j*b*(D//e))%(D)
                ends.update((start+t*D)//a for t in range(a))
        ends=sorted(ends)
        def good(x,scale):
            period=scale*D
            return all(period<4*((x*i+scale*j*b*(D//e))%period)<3*period
                       for i,b in zip(v,z))
        # All internal endpoints come from equality in at least one coordinate.
        spans=[(a,b) for a,b in zip(ends,ends[1:]) if good(a+b,2)]
        best=max([best]+[b-a for a,b in spans])
        if spans and good(0,1):
            assert spans[0][0]==0 and spans[-1][1]==D
            best=max(best,D-spans[-1][0]+spans[0][1])
    return Fraction(best,D)

def main():
    out=csv.writer(sys.stdout,lineterminator='\n')
    out.writerow(['v','e','z','w','floor_e_over_w'])
    for v,lattices in sorted(candidate_lattices().items()):
        for e,z in sorted({label(v,*h) for h in lattices}):
            if simple_possible(v,z,e):
                w=width(v,z,e)
                out.writerow([v,e,z,w,int(e/w) if w else 'empty'])

if __name__=='__main__':
    main()
