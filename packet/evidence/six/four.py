"""Work in Z/N for finite orientations and Z x Z/e for the interval proof."""
from collections import Counter
from fractions import Fraction as F
from itertools import product
from math import floor,gcd
import csv
import sys
from finite import classify,neighbors,order_ok,order_height

families=[
    ((0,0,1),5,(1,2,0),1,F(2,5),F(3,5)),
    ((0,0,1),8,(1,2,0),2,F(2,5),F(3,5)),
    ((0,1,1),4,(1,1,0),2,F(1,5),F(3,10)),
    ((1,2,3),1,(0,0,0),0,F(6,25),F(13,50)),
]

def abstract(v,e,z,j,lo,hi):
    steps=[(s*a,(s*b)%e) for a,b in zip(v,z) for s in (-1,1)]
    heights=[(a*lo+F(j*b,e),a*hi+F(j*b,e)) for a,b in steps]
    assert all(floor(l)==floor(r) for l,r in heights)
    heights=[(l%1,r%1) for l,r in heights]
    minimum=min(min(pair) for pair in heights)
    assert minimum>=F(1,5)
    def step_sum(word):
        return sum(steps[s][0] for s in word),sum(steps[s][1] for s in word)%e
    counts=[]
    for length in (3,4):
        count=0
        for word in product(range(6),repeat=length):
            if step_sum(word) not in steps:
                continue
            if min(sum(heights[s][i] for s in word) for i in (0,1))>=1:
                continue
            count+=1
            assert all(step_sum(word[a:b]) in steps
                       for a in range(length) for b in range(a+1,length+1))
        counts.append(count)
    return minimum,counts

def paths_mod(n,steps,k):
    # Translate a path to start at zero. If its heights strictly rose, the
    # sum of its least positive increments is <n, unchanged by translation.
    arcs=[(s,k*s%n) for s in steps]
    assert all(d for s,d in arcs)
    longest=0
    bad=None
    def visit(path,height):
        nonlocal longest,bad
        longest=max(longest,len(path)-1)
        if len(path)>=4 and path[-1] in steps:
            if bad is None and any((y-x)%n not in steps for i,x in enumerate(path) for y in path[i+1:]):
                bad=tuple(path)
        for s,d in arcs:
            if height+d<n:
                visit(path+[(path[-1]+s)%n],height+d)
    visit([0],0)
    return longest,bad

def finite(last):
    out=csv.writer(sys.stdout,lineterminator='\n')
    out.writerow(['e','n','simple_connected_T','window_T','other_order_T','unsat_T','max_window_path','bad_window_T','first_bad_T_K_path'])
    for v,e,z,j,lo,hi in families:
        for n in range(e,last+1,e):
            m=n//e
            counts=Counter()
            longest=0
            first_bad=''
            for T in range(n):
                if gcd(m,T)!=1:
                    continue
                ds=tuple((a*T+m*b)%n for a,b in zip(v,z))
                steps={s*d%n for d in ds for s in (-1,1)}
                if len(steps)!=6 or 0 in steps:
                    continue
                k=next((k for k in range(j,n,e)
                        if lo.numerator*n < (k*T%n)*lo.denominator
                        and (k*T%n)*hi.denominator < hi.numerator*n),None)
                if k is not None:
                    length,bad=paths_mod(n,steps,k)
                    assert length<=4
                    if bad is None:
                        counts['window']+=1
                        longest=max(length,longest)
                        if T==1:
                            assert order_ok(neighbors(n,ds),order_height(n,k))
                        continue
                    assert m<=5*max(v)
                    counts['bad']+=1
                    if not first_bad:
                        first_bad=str((T,k,bad))
                assert n<=90
                kind,_=classify(n,ds)
                counts['unsat' if kind=='unsat' else 'other']+=1
            out.writerow([e,n,counts['window']+counts['other']+counts['unsat'],counts['window'],counts['other'],
                          counts['unsat'],longest,counts['bad'],first_bad])

if __name__=='__main__':
    if sys.argv[1]=='abstract':
        for row in families:
            print(row[:2],abstract(*row))
    else:
        finite(int(sys.argv[1]))
