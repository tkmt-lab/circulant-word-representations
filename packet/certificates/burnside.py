import math

def all_orbits(n,degree):
    if n<=degree or (degree==5 and n%2):return 0
    units=[k for k in range(1,n) if math.gcd(n,k)==1]
    target=2 if degree==5 else 3
    counts=0
    for k in units:
        unused=set(range(1,(n+1)//2))
        poly=[1]+[0]*target
        while unused:
            d=next(iter(unused))
            j=d
            length=0
            while j in unused:
                unused.remove(j)
                length+=1
                j=min(j*k%n,-j*k%n)
            for i in range(target,length-1,-1):
                poly[i]+=poly[i-length]
        counts+=poly[target]
    assert counts%len(units)==0
    return counts//len(units)
