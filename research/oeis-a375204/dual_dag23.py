"""Prototype a shared proof DAG for every rejected branch of Axis23Certificate.
All Farkas / distance witnesses are normalized nonnegative integer multipliers.
Only final serialization uses gzip. No optimization solver is required.
"""
from itertools import combinations
from functools import lru_cache,reduce
from math import gcd
from collections import Counter
import json,gzip
from pathlib import Path
import Axis23Certificate as G

def det(A):
    if len(A)==0:return 1
    if len(A)==1:return A[0][0]
    if len(A)==2:return A[0][0]*A[1][1]-A[0][1]*A[1][0]
    return G.dot(A[0],G.cross(A[1],A[2]))

def normalized(v):
    g=reduce(gcd,v,0)
    if not g:return None
    if all(t<0 for t in v): v=tuple(-t for t in v)
    if any(t<=0 for t in v): return None
    return tuple(t//g for t in v)

@lru_cache(maxsize=None)
def checked(s):
    normals=[u for u,b in s]
    b=[b for u,b in s]
    k=len(s)
    # Project onto the affine hull using the Gram inverse, testing the KKT signs.
    if k<=3:
        M=tuple(tuple(G.dot(u,v) for v in normals) for u in normals)
        if det(M)>0:
            coeff=tuple(det([list(row[:i])+[x]+list(row[i+1:]) for x,row in zip(b,M)]) for i in range(k))
            if all(t>0 for t in coeff):
                w=normalized(coeff)
                U=tuple(sum(t*u[j] for t,u in zip(w,normals)) for j in range(3))
                C=G.dot(w,b)
                if C>0 and C*C>=6*G.dot(U,U): return 'D',w
    # A minimal positive dependence has rank k-1. Some k-1 coordinates
    # expose its one-dimensional nullspace by signed maximal minors.
    for coords in combinations(range(3),k-1):
        cof=tuple((-1)**i*det([[u[j] for j in coords] for l,u in enumerate(normals) if l!=i]) for i in range(k))
        w=normalized(cof)
        if w and G.dot(w,b)>0 and all(sum(t*u[j] for t,u in zip(w,normals))==0 for j in range(3)):
            return 'F',w
    return None

rowcode={}
nodes={}
types=Counter()
roots=[]
witness_uses=0

def intern(d,v):
    if v not in d:d[v]=len(d)
    return d[v]

def row_id(row):
    return intern(rowcode, (*row[0],row[1]))

def proof(cell):
    global witness_uses
    for k in range(1,5):
        for s in combinations(sorted(cell),k):
            ret=checked(s)
            if ret:
                typ,w=ret
                node=(typ,tuple((row_id(ir),t) for ir,t in zip(s,w)))
                types[typ,k]+=1
                witness_uses+=1
                return intern(nodes,node)
    raise ValueError(('no certificate',cell))

def restrict(cells,rows,den):
    ordered=tuple(sorted(set(rows)))
    keep=[]
    def recurse(cell,i):
        witness=G.has_point(cell)
        if witness is None: return proof(cell)
        if i==len(ordered):
            keep.append(cell)
            v,d=witness
            g=reduce(gcd,(*v,d),0)
            return intern(nodes,('Y',tuple(x//g for x in v),d//g))
        r=ordered[i]
        child=tuple(recurse(cell+((tuple(s*x for x in r),den),),i+1) for s in (-1,1))
        return intern(nodes,('B',row_id((r,den)),*child))
    roots.extend(recurse(cell,0) for cell in cells)
    return keep

if __name__=='__main__':
    G.restrict=restrict
    G.main()
    obj={'rows':list(rowcode),'nodes':list(nodes),'roots':roots}
    # Replay every simple dual inequality independently of how it was selected.
    R=obj['rows']
    for node in obj['nodes']:
        if node[0] not in ('D','F'):continue
        w=node[1]; assert all(t>0 for _,t in w)
        u=[sum(R[j][i]*t for j,t in w) for i in range(4)]
        assert u[3]>0
        assert (u[:3]==[0,0,0] if node[0]=='F' else u[3]**2>=6*sum(t*t for t in u[:3]))
    raw=json.dumps(obj,separators=(',',':')).encode()
    compressed=gzip.compress(raw,mtime=0)
    Path(__file__).with_name('axis23-dag.json.gz').write_bytes(compressed)
    print('roots',len(roots),'distinct root IDs',len(set(roots)),'distinct rows',len(rowcode))
    print('unique nodes',dict(Counter(x[0] for x in nodes)))
    print('leaf uses',dict(types),'total',witness_uses)
    print('JSON bytes',len(raw),'gzip bytes',len(compressed))
