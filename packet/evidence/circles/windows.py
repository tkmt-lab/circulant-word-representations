"""Finite path certificates on the four infinite families. Pure rational arithmetic."""
from fractions import Fraction as F
from itertools import product

# (free coordinates v, torsion modulus e, torsion coordinates z, K mod e,
#  left and right endpoints of the chosen open interval for K*T/N).
WINDOWS = [
    ((0,0,1),5,(1,2,0),1,F(2,5),F(3,5)),
    ((0,0,1),8,(1,2,0),2,F(2,5),F(3,5)),
    ((0,1,1),4,(1,1,0),2,F(1,5),F(3,10)),
    ((1,2,3),1,(0,0,0),0,F(6,25),F(13,50)),
]


def check(v,e,z,k,lo,hi):
    steps = {(s*a,s*b%e) for a,b in zip(v,z) for s in (-1,1)}
    assert len(steps)==6
    # For N>90 the mesh hits the interval, and no new endpoint edges can
    # appear in words of length at most 4 under the cyclic quotient.
    assert 90*(hi-lo)>=e and 90>=5*e*max(v)
    ends = {}
    for a,b in steps:
        lifts = [a*t+F(k*b,e) for t in (lo,hi)]
        assert lifts[0]//1 == lifts[1]//1
        increments = tuple(x%1 for x in lifts)
        assert min(increments)>=F(1,5)
        ends[a,b] = increments
    counts = []
    for length in (3,4):
        accepted = 0
        for word in product(steps,repeat=length):
            def displacement(block):
                return (sum(x for x,y in block),sum(y for x,y in block)%e)
            if displacement(word) not in steps:
                continue
            if min(sum(ends[g][i] for g in word) for i in (0,1))>=1:
                continue
            accepted += 1
            assert all(displacement(word[i:j]) in steps for i in range(length)
                       for j in range(i+1,length+1))
        counts.append(accepted)
    return counts

