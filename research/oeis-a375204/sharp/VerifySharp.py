"""Independently replay the three-square sharp-constant certificates using exact integers."""
from fractions import Fraction as F
from math import comb, isqrt
from pathlib import Path
import json
import sys

def dot(u, v):
    return sum(x*y for x, y in zip(u, v, strict=True))

def turn(p, data):
    (a,b,c,d), index, order, signs = data
    assert a*a+b*b+c*c+d*d == p and index in range(3)
    assert sorted(order)==[0,1,2] and all(s in (-1,1) for s in signs)
    rows=((a*a+b*b-c*c-d*d, 2*(b*c-a*d), 2*(b*d+a*c)),
          (2*(b*c+a*d), a*a-b*b+c*c-d*d, 2*(c*d-a*b)),
          (2*(b*d-a*c), 2*(c*d+a*b), a*a-b*b-c*c+d*d))
    assert all(dot(u,v)==(p*p if i==j else 0)
               for i,u in enumerate(rows) for j,v in enumerate(rows))
    return tuple(signs[i]*rows[index][order[i]] for i in range(3))

def check_tree(p, tree, path):
    if tree[0] == 'L':
        assert len(tree)==2 and tree[1]
        coeff=[0]*len(path)
        for i,weight in tree[1]:
            assert 0<=i<len(path) and isinstance(weight,int) and weight>0
            coeff[i]+=weight
        u=tuple(dot(coeff, [r[j] for r in path]) for j in range(3))
        b=dot(coeff,[r[3] for r in path])
        assert b>0 and 25*b*b >= 507*dot(u,u)
        return (0,1)
    assert tree[0]=='B' and len(tree)==4
    row=turn(p,tree[1])
    left=check_tree(p,tree[2],path+[tuple(-e for e in row)+(p,)])
    right=check_tree(p,tree[3],path+[row+(p,)])
    return (1+left[0]+right[0],left[1]+right[1])

def polynomial():
    # All polynomial arrays here are in increasing monomial degree.
    basis=[[F(1)],[F(0),F(1)]]
    for k in range(1,52):
        a,b=basis[-1],basis[-2]
        basis.append([((2*k+1)*(a[i-1] if i else 0)-k*(b[i] if i<len(b) else 0))/(k+1)
                      for i in range(k+2)])
    original=[F(0)]*53
    for i in range(26):
        t=(-1)**i*comb(25,i)
        original[2*i]+=F(25,507)*t
        original[2*i+2]-=t
    rest=original[:]
    coeff=[]
    for b in reversed(basis):
        c=rest[len(b)-1]/b[-1]
        coeff.append(c)
        for i,v in enumerate(b):
            rest[i]-=c*v
    assert all(v==0 for v in rest)
    coeff.reverse()
    assert all(v==0 for v in coeff[1::2])
    a=coeff[0]; s=sum(map(abs,coeff[1:]))
    assert a>0 and 4*s*s < 3489*a*a
    return a,4*s*s/(a*a)

def main(path):
    path=Path(path)
    rows=[json.loads(l) for l in path.read_text().splitlines() if l.strip()]
    ps=[p for p in range(3,4001) if all(p%k for k in range(2,isqrt(p)+1))]
    assert [r[0] for r in rows]==ps
    counts=[check_tree(p,t,[(1,0,0,1),(-1,1,0,0),(0,-1,1,0)]) for p,t in rows]
    a,q=polynomial()
    triples=[(x,y,z) for x in range(23) for y in range(x,23) for z in range(y,23) if x*x+y*y+z*z==507]
    assert min(x for x,y,z in triples)==5
    print(len(ps),'odd primes with certificates;',sum(k for k,l in counts),'splits;',sum(l for k,l in counts),'terminal inequalities')
    print('Largest number of splits in a proof:',max(k for k,l in counts))
    print('Legendre constant term:',a,'; exact threshold:',q)
    print('Sorted representations of 507:',triples)

if __name__=='__main__':
    main(sys.argv[1] if len(sys.argv)>1 else Path(__file__).with_name('rows.jsonl'))
