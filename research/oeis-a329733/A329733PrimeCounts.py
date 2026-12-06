"""Exact counts of optimal cube-product sets at each odd prime through a bound.

Keep A329733Verify.py in the same directory. Requires Python and NumPy.
Run: python3 A329733PrimeCounts.py 499

For p > 5 all three multiples of p through 3p are forced. Their product is
6*p^3. Each optional n contributes 1 + chi(n), with chi specified by a choice
of third root of unity at each prime. The average of chi(6) times these terms
counts exactly the subsets whose product, times 6, has zero residues modulo
3. A positive result therefore establishes the first endpoint is 3p.
Eliminate one prime at a time and keep both integer coordinates of the
Eisenstein integer. No complex floating-point arithmetic is used.
"""
from itertools import product
import sys
import numpy as np
from A329733Verify import factors, possible_positions, PRIMES, exact_count

def factor(values, optional):
    v=tuple(q for q,e in values.items() if e%3)
    arr=np.empty((3,)*len(v),object); imag=np.empty_like(arr)
    for indices in product(range(3),repeat=len(v)):
        x=sum(i*values[q] for i,q in zip(indices,v))%3
        a,b=[(1,0),(0,1),(-1,-1)][x]
        arr[indices]=a+int(optional);imag[indices]=b
    return (v,arr,imag)

def merged(factors,union):
    x,y=1,0
    for v,a,b in factors:
        shape=tuple(3 if q in v else 1 for q in union)
        a=a.reshape(shape);b=b.reshape(shape)
        x,y=x*a-y*b, (x-y)*b+y*a
    return x,y

def prime_count(p):
    if p<=5:return exact_count(p)[1],0
    # If a valid set occurs at 3p then this is its first endpoint.
    # p, 2p and 3p must all occur by the p valuation (p>3).
    active=possible_positions(p,3*p)
    fs=[factor(dict(sorted(facts.items())),True)
        for n,facts in active.items() if n not in (p,2*p,3*p)]
    fs.append(factor({2:1,3:1},False))  # forced product = 6*p^3
    width=0
    while True:
        scopes=[set(f[0]) for f in fs]
        vars=set().union(*scopes)
        if not vars:break
        def scope(q):
            return set().union(*(s for s in scopes if q in s))
        q=min(vars,key=lambda q:(len(scope(q)),-q))
        union=sorted(scope(q))
        width=max(width,len(union))
        if width>14:raise MemoryError((p,width))
        used=[f for f in fs if q in f[0]]
        fs=[f for f in fs if q not in f[0]]
        x,y=merged(used,union)
        axis=union.index(q)
        x=np.asarray(x.sum(axis=axis),dtype=object)
        y=np.asarray(y.sum(axis=axis),dtype=object)
        if np.any(x%3) or np.any(y%3): raise ArithmeticError('character average')
        remaining=tuple(t for t in union if t!=q)
        fs.append((remaining,np.asarray(x//3,dtype=object),np.asarray(y//3,dtype=object)))
    x,y=merged(fs,())
    if y!=0 or x<=0:raise ArithmeticError((p,x,y))
    return int(x),width

if __name__=='__main__':
    bound=int(sys.argv[1]) if len(sys.argv)>1 else 499
    low=int(sys.argv[2]) if len(sys.argv)>2 else 3
    if not 3 <= low <= bound <= 10000:
        raise ValueError("Require 3 <= first prime bound <= final bound <= 10000")
    previous_count=0
    for p in PRIMES:
        if p<low:continue
        if p>bound:break
        a,w=prime_count(p)
        print(p,a,w,flush=True)
        if a<=previous_count:
            print("Strict comparison failed at prime",p,file=sys.stderr)
        previous_count=a
