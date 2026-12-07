"""Exact global-minimum test in 3D: |coordinates|>=1 and squared norm <6.
An inequality is u.x>=k, where u is integer. A nonempty polyhedron has a
nearest point to the origin. It is the projection onto the affine hull of
its minimal face, given by at most three linearly independent tight normals.
"""
from itertools import combinations, permutations, product
from math import isqrt
from functools import lru_cache
from collections import Counter

def matrices(p):
    # Sort unsigned-output rows as the search tests the smallest absolute coordinate.
    mats = set()
    for a, b, c, d in product(range(-isqrt(p), isqrt(p)+1), repeat=4):
        if a*a+b*b+c*c+d*d != p:
            continue
        r=((a*a+b*b-c*c-d*d, 2*(b*c-a*d), 2*(b*d+a*c)),
           (2*(b*c+a*d), a*a-b*b+c*c-d*d, 2*(c*d-a*b)),
           (2*(b*d-a*c), 2*(c*d+a*b), a*a-b*b-c*c+d*d))
        for perm in permutations(range(3)):
            for s in product((-1,1),repeat=3):
                rr=[tuple(s[j]*row[perm[j]] for j in range(3)) for row in r]
                rr=tuple(sorted(min(row,tuple(-a for a in row)) for row in rr))
                mats.add(rr)
    for r in mats:
        assert all(sum(c*c for c in row)==p**2 for row in r)
        assert all(sum(a*b for a,b in zip(r[i],r[j]))==0 for i,j in [(0,1),(0,2),(1,2)])
    return sorted(mats)


def dot(x,y):
    return sum(a*b for a,b in zip(x,y))


def mul(a,b):
    return tuple(tuple(dot(r,c) for c in zip(*b)) for r in a)


def representatives(v, mats,p):
    return [R for R in mats if all(dot(row,v)%p==0 for row in R)]


def canon_row(r):
    return min(r,tuple(-a for a in r))




def cross(a,b):
    return (a[1]*b[2]-a[2]*b[1],a[2]*b[0]-a[0]*b[2],a[0]*b[1]-a[1]*b[0])

def project(k):
    (a,e)=k[0]
    aa=dot(a,a)
    if len(k)==1: return tuple(e*s for s in a),aa
    (b,f)=k[1]
    if len(k)==2:
        bb,ab=dot(b,b),dot(a,b)
        div=aa*bb-ab*ab
        return tuple((e*bb-f*ab)*x+(f*aa-e*ab)*y for x,y in zip(a,b)),div
    c,g=k[2]
    bc,ca,ab=cross(b,c),cross(c,a),cross(a,b)
    div=dot(a,bc)
    return tuple((e*x+f*y+g*z)*(1 if div>0 else -1) for x,y,z in zip(bc,ca,ab)),abs(div)

@lru_cache(maxsize=200000)
def near(active):
    v,d=project(active)
    return (v,d) if d>0 and dot(v,v)<6*d*d else None

def has_point(rows):
    for k in (1,2,3):
        for active in combinations(rows,k):
            cand=near(active)
            if cand is None: continue
            v,d=cand
            if all(dot(a,v)>=b*d for a,b in rows): return cand
    return None

START=(((1,0,0),1),((-1,1,0),0),((0,-1,1),0))
def restrict(cells,rows,den):
    for row in sorted(set(rows)):
        nexts=[]
        for cell in cells:
            for s in (-1,1):
                a=tuple(s*c for c in row)
                child=cell+((a,den),)
                if has_point(child):nexts.append(child)
        cells=nexts
        if not cells: break
    return cells

def main():
    p=23
    mats=matrices(p)
    sq={i*i%p for i in range(p)}
    seeds=[]
    all_lines=[(1,a,b) for a,b in product(range(p),repeat=2)]+[(0,1,c) for c in range(p)]+[(0,0,1)]
    assert len(all_lines)==p*p+p+1
    assert len(mats)==p+1
    assert sum(dot(v,v)%p not in sq for v in all_lines)==276
    for v in all_lines:
        if dot(v,v)%p in sq:continue
        moves=representatives(v,mats,p)
        keep=restrict([START],{r for M in moves for r in M},p)
        if keep:seeds.append((v,moves,keep))
    expected={(1,1,17):(3,3,5),(1,13,13):(2,3,3)}
    assert {v for v,_,_ in seeds}==expected.keys()
    print('one-step global survivors',len(seeds),[(v,len(k)) for v,_,k in seeds],flush=True)
    for v,moves,keep in seeds:
        exceptional=[]
        distribution=Counter()
        for a,b in product(range(p),repeat=2):
            i=next(j for j,c in enumerate(v) if c)
            lift=list(v)
            idx=[t for t in range(3) if t!=i]
            lift[idx[0]]+=p*a; lift[idx[1]]+=p*b
            rows=set()
            for A in moves:
                w=tuple(dot(r,lift)//p for r in A)
                for B in representatives(w,mats,p):
                    for r in mul(B,A):
                        row=canon_row(r)
                        if not all(c%p==0 for c in row):rows.add(row)
            after=restrict(keep,rows,p*p)
            if after:exceptional.append((tuple(lift),has_point(after[0])))
            distribution[len(after)]+=1
        axis=expected[v]
        P=p*p
        normalized=tuple(i*pow(axis[0],-1,P)%P for i in axis)
        assert [lift for lift,_ in exceptional]==[normalized]
        print('seed',v,'surviving lifts',len(exceptional),exceptional[:8],flush=True)

def axis_arithmetic():
    p=23
    P=p*p
    axes=[(2,3,3),(3,3,5)]
    mats=[((-13,6,18),(18,-3,14),(6,22,-3)),
          ((6,-13,18),(22,6,-3),(-3,18,14))]
    for v,M,c in zip(axes,mats,[-42,3]):
        vv=dot(v,v)
        assert all(dot(M[i],M[j])==(P if i==j else 0) for i in range(3) for j in range(3))
        assert tuple(dot(row,v) for row in M)==tuple(p*t for t in v)
        assert tuple(dot(row,v) for row in zip(*M))==tuple(p*t for t in v)
        # vv*(M+M.transpose - c*I) = (2p-c)*v*v.transpose.
        assert all(vv*(M[i][j]+M[j][i]-(c if i==j else 0))==(2*p-c)*v[i]*v[j]
                   for i in range(3) for j in range(3))
        tested=set()
        for w in axes:
            for perm in permutations(w):
                for sg in product((-1,1),repeat=3):
                    z=tuple(s*t for s,t in zip(sg,perm))
                    tested.add(z)
        winners=[z for z in tested if (dot(v,z)**2-vv*dot(z,z))%P==0]
        assert set(winners)=={v,tuple(-x for x in v)}
        print('axis',v,'verified signed candidates',len(tested),'matches',len(winners),'trace on transverse plane',str(c)+'/23')

if __name__=='__main__':
    main()
    axis_arithmetic()

