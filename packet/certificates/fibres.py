

def fibre(n,t):
    m = n//2
    for d in t:
        if d<m-d and m-d in t:
            x, = set(t)-{d,m-d}
            return d,x
    return None
