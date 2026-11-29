"""Independent Laurent multiplication and restriction to a line of characters."""
from collections import Counter
from itertools import combinations_with_replacement,product
from planes import cross,support,weight

def powers():
    rows=[{0:1}]
    for _ in range(9):
        new=Counter()
        for k,c in rows[-1].items():
            new[k]+=2*c
            new[k-1]-=c
            new[k+1]-=c
        rows.append(new)
    return rows

def main():
    coeff=powers()
    def tensor(degrees,h):
        a,b,c=[coeff[j].get(x,0) for j,x in zip(degrees,h)]
        return a*b*c
    W={}
    for h in product(range(-4,5),repeat=3):
        w=sum(tensor(q,h) for q in [(4,3,3),(3,4,3),(3,3,4)])-10*tensor((3,3,3),h)
        assert w==weight(h)
        if w:
            W[h]=w
    pts=support()
    print('constant/support pairs',W[(0,0,0)],len(pts))
    print('g all-multiplier negative-phase')
    for h in combinations_with_replacement(range(5),3):
        if h==(0,0,0) or h[1]>3:
            continue
        print(''.join(map(str,h)),*(sum(W.get(tuple(t*x for x in h),0)*
              (-1 if eps==-1 and t%2 else 1) for t in range(-4,5)) for eps in [1,-1]))
    for h,j,cut in [((0,0,3),2,6),((0,1,2),6,32),((1,1,1),8,24)]:
        if h==(0,0,3):
            terms=[sum(tensor(q,(0,0,3*t)) for t in range(-3,4))
                   for q in ((3,2,1),(2,3,1),(2,2,1))]
            print(h,'all three terms',terms,'average',terms[0]+terms[1]-cut*terms[2])
        else:
            def moment(k):
                return sum(tensor((k,k,k),tuple(t*x for x in h)) for t in range(-k,k+1))
            print(h,'moments',moment(j+1),moment(j),'average',moment(j+1)-cut*moment(j))
    # Independent upper bound check for the unused rank-three odd-average branch.
    largest=0
    for i,h in enumerate(pts):
        for j in range(i+1,len(pts)):
            a,b,c=cross(h,pts[j])
            largest=max(largest,max((abs(a*x+b*y+c*z) for x,y,z in pts[j+1:]),default=0))
    print('maximum absolute determinant',largest)

if __name__=='__main__':
    main()
