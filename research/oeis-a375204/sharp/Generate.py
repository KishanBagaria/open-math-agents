"""Generate exact certificates for the finite odd-prime cone cover."""
from functools import lru_cache
from itertools import combinations, permutations, product
from math import gcd, isqrt
from pathlib import Path
import json
import sys

BASE=((1,0,0,1),(-1,1,0,0),(0,-1,1,0))
PERMS=tuple(permutations(range(3)))
SIGNS=tuple(product((-1,1),repeat=3))
def dot(x,y): return sum(a*b for a,b in zip(x,y))
def cross(a,b):
    return (a[1]*b[2]-a[2]*b[1],a[2]*b[0]-a[0]*b[2],a[0]*b[1]-a[1]*b[0])
def det(rows):
    if len(rows)==0:return 1
    if len(rows)==1:return rows[0][0]
    if len(rows)==2:return rows[0][0]*rows[1][1]-rows[0][1]*rows[1][0]
    return dot(rows[0],cross(*rows[1:]))
def rows_for(p):
    buckets=[[] for _ in range(p+1)]
    for a in range(isqrt(p)+1):
        for b in range(a,isqrt(p-a*a)+1): buckets[a*a+b*b].append((a,b))
    # Signed permutations of the three coordinates of any Euler row are admissible.
    rows={}
    for t,B in enumerate(buckets):
        for a,b in B:
            for c,d in buckets[p-t]:
                if b>c:continue
                q=(a,b,c,d)
                u=((a*a+b*b-c*c-d*d,2*(b*c-a*d),2*(b*d+a*c)),
                   (2*(b*c+a*d),a*a-b*b+c*c-d*d,2*(c*d-a*b)),
                   (2*(b*d-a*c),2*(c*d+a*b),a*a-b*b-c*c+d*d))
                for j,v in enumerate(u):
                    for s in PERMS:
                        for e in SIGNS:
                            r=tuple(e[i]*v[s[i]] for i in range(3))
                            if next((x for x in r if x),0)>0 and min(r)<0:
                                rows.setdefault(r,(q,j,s,e))
    return rows

@lru_cache(maxsize=None)
def projections(active):
    a=active[0][:3];e=active[0][3];aa=dot(a,a)
    if len(active)==1: return tuple(e*x for x in a),aa
    b=active[1][:3];f=active[1][3];bb=dot(b,b);ab=dot(a,b)
    if len(active)==2:
        return tuple((e*bb-f*ab)*x+(f*aa-e*ab)*y for x,y in zip(a,b)),aa*bb-ab*ab
    c=active[2][:3];g=active[2][3]
    bc,ca,ab=cross(b,c),cross(c,a),cross(a,b);D=dot(a,bc)
    return tuple((e*x+f*y+g*z)*(1 if D>0 else -1) for x,y,z in zip(bc,ca,ab)),abs(D)
def point(cell):
    for k in range(1,4):
        for active in combinations(cell,k):
            v,d=projections(active)
            if d>0 and 25*dot(v,v)<507*d*d and all(dot(h[:3],v)>=h[3]*d for h in cell):
                return v,d
    return None

@lru_cache(maxsize=None)
def dual(active):
    normals=[h[:3] for h in active];b=[h[3] for h in active];k=len(b)
    if k<=3:
        A=[[dot(a,c) for c in normals] for a in normals]
        W=tuple(det([row[:i]+[rhs]+row[i+1:] for row,rhs in zip(A,b)]) for i in range(k))
        if min(W)>0:
            U=tuple(sum(w*r[j] for w,r in zip(W,normals)) for j in range(3));B=dot(W,b)
            if B>0 and 25*B*B>=507*dot(U,U):return tuple(w//gcd(*W) for w in W)
    for coords in combinations(range(3),k-1):
        W=tuple((-1)**i*det([[u[j] for j in coords] for l,u in enumerate(normals) if l!=i]) for i in range(k))
        if max(W)<0:W=tuple(-w for w in W)
        if min(W)>0 and dot(W,b)>0 and all(sum(w*u[j] for w,u in zip(W,normals))==0 for j in range(3)):
            return tuple(w//gcd(*W) for w in W)
    return None
def leaf(cell):
    for k in range(1,5):
        for ix in combinations(range(len(cell)),k):
            W=dual(tuple(cell[i] for i in ix))
            if W:return ['L',list(zip(ix,W))]
    raise ValueError('no dual')
def samples(p):
    # Rational directions are only a heuristic for choosing the next split.
    return [(8,b,c) for b in range(8,26,2) for c in range(b,36,2) if 25*(64+b*b+c*c)<507*64]
def certificate(p):
    rows=rows_for(p)
    rays=samples(p)
    # Only keep a few representative rows per coarse direction, to bound search time.
    bins={}
    for r in rows:
        key=tuple((19*x)//p for x in r)
        if key not in bins:bins[key]=r
    choices=list(bins.values())
    masks={r:sum(1<<i for i,v in enumerate(rays) if 507*dot(r,v)**2<25*p*p*dot(v,v)) for r in choices}
    def walk(cell,mask):
        h=point(cell)
        if h is None:return leaf(cell)
        v,d=h
        ls=[r for r in choices if abs(dot(r,v))<p*d]
        if not ls:ls=[r for r in rows if abs(dot(r,v))<p*d]
        if not ls:raise ValueError(('uncovered',p,v,d,cell))
        r=max(ls,key=lambda r:((mask&masks.get(r,0)).bit_count(),-abs(dot(r,v))))
        unseen=mask&~masks.get(r,0)
        negmask=sum(1<<i for i,w in enumerate(rays) if unseen>>i&1 and dot(r,w)<0)
        branches=[walk(cell+(tuple(s*x for x in r)+(p,),),sub) for s,sub in ((-1,negmask),(1,unseen^negmask))]
        return ['B',rows[r],*branches]
    out=walk(BASE,(1<<len(rays))-1)
    projections.cache_clear();dual.cache_clear()
    return out
def prime(p):return p>=2 and all(p%j for j in range(2,isqrt(p)+1))
def count(t):return 0 if t[0]=='L' else 1+count(t[2])+count(t[3])
if __name__=='__main__':
    lo,hi=map(int,sys.argv[1:3]); dest=Path(sys.argv[3])
    with dest.open('w') as f:
        for p in range(lo,hi+1):
            if p<3 or not prime(p): continue
            t=certificate(p);print(json.dumps([p,t],separators=(',',':')),file=f,flush=True)
            if p<70 or p%100<10:print(p,count(t),flush=True)
