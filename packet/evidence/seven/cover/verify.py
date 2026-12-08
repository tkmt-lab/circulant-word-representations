"""Replay the exact covering and finite obstruction calculations."""
from collections import Counter
from math import gcd
import os
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory

from orders import band, construct, cyclic_order_ok, mult, representatives, shortcut, steps
from refute import solve
from relations import lines, planes, roots, unique_lines

HERE = Path(__file__).resolve().parent
def rejection_controls():
    # A concrete bad path, a good equal-weight-fibre order, and an invalid permutation.
    t=(1,2,3)
    s=steps(12,t)
    path=list(range(7))
    assert all((v-u)%12 in s for u,v in zip(path,path[1:]))
    assert 6 in s and 4 not in s
    assert shortcut(12,t,mult(12,1)) and not cyclic_order_ok(12,t,1)
    assert not shortcut(12,t,mult(12,3)) and cyclic_order_ok(12,t,3)
    try:
        shortcut(12,t,[0]*12)
    except ValueError:
        pass
    else:
        raise AssertionError("accepted a repeated vertex")
    good_order = mult(12,3)
    assert [good_order.index(v) for v in range(4)] == sorted(good_order.index(v) for v in range(4))
    assert all((v-u)%12 in s for u in range(4) for v in range(u+1,4))
    assert band(12,t) is None
    assert band(14,(1,3,5))==7 and gcd(7,14)>1
    # Refuter also has to return a valid orientation on a positive instance.
    *_,order=solve(12,t)
    assert order is not None and not shortcut(12,t,order)
    print("controls PASS")

def run_lines(executable=None):
    fam=list(unique_lines())
    data=''.join(' '.join(map(str,(h,*(v for row in rows for v in row))))+'\n'
                 for h,rows in fam)
    print("frequency-types",len(list(roots())),"planes",len(list(planes())),
          "raw-lines",sum(1 for _ in lines()),"representative-lines",len(fam))
    def replay(exe):
        return subprocess.run([str(exe)],input=data,text=True,capture_output=True,check=True)
    if executable is None:
        with TemporaryDirectory() as tmp:
            exe=Path(tmp)/'line_check'
            env=dict(os.environ,TMPDIR=tmp)
            subprocess.run(['g++','-O2','-std=c++17',str(HERE/'line_check.cpp'),'-o',str(exe)],
                           check=True,env=env)
            result=replay(exe)
    else:
        result=replay(executable)
    print(result.stdout,end='')
    residual=set()
    checked=None
    for row in result.stdout.splitlines():
        w=row.split()
        if w[0]=='residual':
            n,*t=map(int,w[1:])
            residual.add((n,tuple(t)))
        if w[0]=='lines':
            checked=int(w[1])
    assert checked==len(fam)
    return residual

def independent_finite(residual):
    counts=Counter()
    failed=set()
    for n in range(8,81,2):
        for t in representatives(n):
            counts['all']+=1
            witness=construct(n,t)
            if witness is None:
                assert all(shortcut(n,t,mult(n,k)) for k in range(1,n,2))
                failed.add((n,t))
                continue
            k,order=witness
            assert k%2==1 and not shortcut(n,t,order)
            counts['open' if band(n,t) is not None else 'other']+=1
    assert failed=={(n,t) for n,t in residual if n<=80}
    print("direct N<=80",dict(sorted(counts.items())),"failed odd orders",len(failed))
    for n,t in sorted(residual):
        assert construct(n,t) is None
        nodes,conflicts,leaves,order=solve(n,t)
        if order is not None:
            raise AssertionError(("unclassified positive",n,t,order))
        assert nodes==2*(conflicts+leaves)-1
        print("UNSAT",n,*t,"nodes",nodes,"conflicts",conflicts,"complete",leaves)

if __name__=='__main__':
    if not __debug__:
        raise SystemExit('run without -O')
    rejection_controls()
    if len(sys.argv)>2:
        raise SystemExit('usage: verify.py [compiled line_check]')
    executable=Path(sys.argv[1]).resolve() if len(sys.argv)==2 else None
    independent_finite(run_lines(executable))
    print("PASS")
