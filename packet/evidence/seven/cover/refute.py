"""Exact edge-orientation search with necessary cycle constraints and DAG checks."""
from itertools import combinations
from orders import steps, shortcut

def solve(n, t):
    s = steps(n,t)
    adj = [sorted((x+d)%n for d in s) for x in range(n)]
    edges = [(x,y) for x in range(n) for y in adj[x] if x<y]
    label = {edge:i+1 for i,edge in enumerate(edges)}
    def lit(x,y):
        return label[x,y] if x<y else -label[y,x]
    clauses = [(lit(0,x),) for x in adj[0]]
    def cycles(path):
        x = path[-1]
        if len(path)>=3 and path[0] in adj[x] and path[1]<x:
            around = [lit(u,v) for u,v in zip(path,path[1:]+path[:1])]
            incomplete = any(v not in adj[u] for u,v in combinations(path,2))
            for sign in (1,-1):
                cl = [sign*d for d in around]
                clauses.append(tuple(cl))
                if incomplete:
                    for i in range(len(cl)):
                        clauses.append(tuple(-e if j==i else e for j,e in enumerate(cl)))
        if len(path)<5:
            for y in adj[x]:
                if y>path[0] and y not in path:
                    cycles(path+[y])
    for x in range(n):
        cycles([x])
    # Unit propagation by two watched literals, backtrack on every free edge.
    watches = {}
    c = [list(k) for k in clauses if len(k)>1]
    for i,cl in enumerate(c):
        for w in cl[:2]:
            watches.setdefault(w,[]).append(i)
    val = [0]*(len(edges)+1)
    trail = []
    def assign(l):
        v = abs(l)
        sign = 1 if l>0 else -1
        if val[v]:
            return val[v]==sign
        trail.append(l)
        val[v]=sign
        return True
    for cl in clauses:
        if len(cl)==1:
            assert assign(cl[0])
    def propagate(start):
        while start<len(trail):
            false=-trail[start]
            start+=1
            ws=watches.get(false,[])
            j=0
            while j<len(ws):
                i=ws[j]
                cl=c[i]
                if cl[0]==false:
                    cl[0],cl[1]=cl[1],cl[0]
                other=cl[0]
                if val[abs(other)]*other>0:
                    j+=1
                    continue
                for k in range(2,len(cl)):
                    h=cl[k]
                    if val[abs(h)]*h>=0:
                        cl[1],cl[k]=h,false
                        watches.setdefault(h,[]).append(i)
                        ws[j]=ws[-1]
                        ws.pop()
                        break
                else:
                    if not assign(other):
                        return False
                    j+=1
        return True
    nodes=leaves=conflicts=0
    def visit(start):
        nonlocal nodes,leaves,conflicts
        nodes+=1
        if not propagate(start):
            conflicts+=1
            return None
        if 0 not in val[1:]:
            leaves+=1
            inc=[sum(val[abs(lit(y,x))]*lit(y,x)>0 for y in adj[x]) for x in range(n)]
            stack=[x for x in range(n) if inc[x]==0]
            order=[]
            while stack:
                x=stack.pop()
                order.append(x)
                for y in adj[x]:
                    if val[abs(lit(x,y))]*lit(x,y)>0:
                        inc[y]-=1
                        if inc[y]==0:
                            stack.append(y)
            return order if len(order)==n and not shortcut(n,t,order) else None
        v=val.index(0,1)
        base=len(trail)
        for q in (v,-v):
            assign(q)
            answer=visit(base)
            if answer is not None:
                return answer
            while len(trail)>base:
                val[abs(trail.pop())]=0
        return None
    order=visit(0)
    return nodes,conflicts,leaves,order
