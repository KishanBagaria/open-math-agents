"""Replay the MO-503833 prime/order certificates using just the Python standard library."""
import json
from functools import cache
from math import prod
from pathlib import Path

cert = json.loads(Path(__file__).with_name('pratt.json').read_text())

@cache
def verify(n):
    if n==2: return
    assert n>2
    base,factors=cert[str(n)]
    assert all(2<=q<n and e>0 for q,e in factors)
    assert len({q for q,e in factors})==len(factors)
    assert prod(q**e for q,e in factors)==n-1
    for q,e in factors: verify(q)
    assert pow(base,n-1,n)==1
    assert all(pow(base,(n-1)//q,n)!=1 for q,e in factors)
    # The base has order n−1 in the unit group. Its cardinality is at most
    # n−1, with equality precisely if n is prime.

for p in (5,17,23,101,167,191):
    n=(2**p+1)//3
    verify(p);verify(n)
    assert cert[str(n)][0]==-3
    assert n%3!=0 and pow(-2,p,n)==1 and (-2)%n!=1
    h={pow(-2,j,n) for j in range(p)}
    assert len(h)==p and h.isdisjoint({-v%n for v in h})
    print(f'p={p}: N={n}, ord_N(-3)=N-1, deg(g_p)={2**p-2}')
print(f'{len(cert)} nontrivial Lucas certificates checked.')
