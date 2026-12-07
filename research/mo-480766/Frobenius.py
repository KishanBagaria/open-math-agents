"""Count fibers of Y^2=X^3-(t^4+1) over small finite extensions."""
import sys
from itertools import product
from math import gcd


def field(p, r):
    q = p**r
    for low in product(range(p), repeat=r):
        if not low[0]: continue
        def shift(x):
            top, x = divmod(x, q//p)
            if not top: return x*p
            x *= p
            z, w = 0, 1
            for a in low:
                x, b = divmod(x,p)
                z += w*((b-top*a)%p); w *= p
            return z
        exp, v = [], 1
        while True:
            exp.append(v); v = shift(v)
            if v==1: break
        if len(exp)==q-1: break
    else: raise ValueError('no primitive modulus')
    log = [0]*q
    for i,v in enumerate(exp):log[v]=i
    return q, exp, log, low


def trace(p, r):
    q, ex, lo, poly=field(p,r)
    def add(x,y):
        z=0; w=1
        while y:
            x, u=divmod(x,p); y,v=divmod(y,p)
            z += (u+v)%p*w;w*=p
        return z+w*x
    def power(x,n):return ex[(lo[x]*n)%(q-1)] if x else 0
    def chi(x):return 0 if not x else 1-2*(lo[x]%2)
    g=gcd(6,q-1);h=[0]*g
    for t in range(q):
        val=add(power(t,4),1)
        if val:h[lo[val]%g]+=1
    sums=[sum(chi(add(power(x,3),ex[(i+(q-1)//2)%(q-1)])) for x in range(q)) for i in range(g)]
    raw=sum(a*b for a,b in zip(h,sums)); assert raw%q==0
    print(p,r,q,poly,h,sums,raw//q,flush=True)
    return raw//q


if __name__=='__main__':
    p=int(sys.argv[1]) if len(sys.argv)>1 else 5
    traces=[0]+[trace(p,i) for i in range(1,7)]
    coeffs=[1]
    for j in range(1,7):
        v=-sum(coeffs[j-i]*traces[i] for i in range(1,j+1)); assert v%j==0;coeffs.append(v//j)
    print('det(I−uFrob)',coeffs,'at u=1:', sum(coeffs))
