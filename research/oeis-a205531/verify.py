"""Replay semiprime certificates with standard Python. Run beside certificates.json."""
from itertools import combinations
from math import comb, gcd, prod
from pathlib import Path
import json

def verify_primes(records):
    known=set()
    for p,a,fs in records:
        assert p>=2 and p not in known and set(fs)<=known and prod(fs)==p-1
        assert pow(a,p-1,p)==1
        assert all(gcd(pow(a,(p-1)//r,p)-1,p)==1 for r in set(fs))
        known.add(p)
    return known

def verify_identity(g,m,left,right):
    # Two polynomials of degree at most 2g+2 agree identically if they agree
    # at 2g+3 distinct integers. Horner evaluation keeps this check independent
    # of the coefficient multiplication used by the Lean kernel.
    assert max(len(left),len(right))<=g+2
    def at(cs,x):
        v=0
        for c in reversed(cs):v=v*x+c
        return v
    for x in range(2*g+3):
        h=10-x
        assert at(left,x)*(x**(g+1)-x)+at(right,x)*(h**(g+1)-h)==m

def mm(a,b,p):
    return tuple(tuple(sum(a[i][k]*b[k][j] for k in (0,1))%p for j in (0,1)) for i in (0,1))
def congruence(p,n,y):
    # The columns are the coordinates of (2+X) and X(2+X) in basis 1,X.
    a=((2%p,(-1)%p),(1,(2+y)%p));r=((1,0),(0,1))
    for c in bin(n+1)[2:]:
        r=mm(r,r,p)
        if c=='1':r=mm(r,a,p)
    return (r[0][0],r[1][0])==((5+2*y)%p,0)
def check(blob):
    primes=verify_primes(blob['lucas'])
    assert [c['g'] for c in blob['cases']]==[1]+list(range(2,31,2))
    total=0
    for c in blob['cases']:
        g,m,fs=c['g'],c['integer'],c['factorization']
        verify_identity(g,m,c['bezout_left'],c['bezout_right'])
        assert m>0 and prod(fs)==m and set(fs)<=primes
        generators={int(p):a for p,a in c['root_generators'].items()}
        assert set(generators)=={p for p in fs if (p-1)%g==0}
        ys={}
        for p,a in generators.items():
            r={pow(a,j,p) for j in range(g)}
            assert len(r)==g and all(pow(x,g,p)==1 for x in r)
            r.add(0)
            ys[p]=[0,1] if p==2 else [((x-5)*pow(2,-1,p))%p for x in r if (10-x)%p in r]
        pairs=[(p,q) for p,q in combinations(sorted(ys),2) if gcd(p-1,q-1)==g]
        for p,q in pairs:
            n=p*q
            assert any(all(not (congruence(r,n,y) and congruence(r,n,-y)) for y in ys[r]) for r in (p,q))
        total+=len(pairs)
        print(f'g={g:2d}   candidate primes={len(ys):2d}   pairs ruled out={len(pairs):4d}')
    print(f'Verified {total} pairs, {len(primes)} Lucas certificates, and all 16 Bezout identities.')
if __name__=='__main__':
    check(json.loads(Path(__file__).with_name('certificates.json').read_text()))
