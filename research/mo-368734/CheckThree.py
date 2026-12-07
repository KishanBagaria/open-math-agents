"""Replay the six good-prime Frobenius profiles with elementary polynomial long division."""
from pathlib import Path
from importlib.util import spec_from_file_location, module_from_spec
import sys

def replay(two, p):
    x=two.X
    # Integer iteration before reduction; only three polynomials of degree <= 125.
    def prod(a,b):
        c=[0]*(len(a)+len(b)-1)
        for i,z in enumerate(a):
            for j,t in enumerate(b):c[i+j]+=z*t
        return c
    fs=[x]
    for _ in range(3):
        v=fs[-1];w=prod(v,v);u=prod(prod(w,w),v);u[0]+=3;fs.append(u)
    f,r=two.quotient(two.difference(fs[3],x,p),two.difference(fs[1],x,p),p)
    deriv=two.trim([i*f[i]%p for i in range(1,len(f))])
    assert not r and len(f)==121 and len(two.gcd(f,deriv,p))==1 and len(two.gcd(f,two.difference(fs[1],x,p),p))==1
    z=x;cycles=[]
    for k in range(1,41):
        z=two.fpow(z,p,f,p)
        a=[len(two.gcd(f,two.difference(z,u,p),p))-1 for u in fs[:3]]
        for l,t,v in cycles:
            if k%l==0:a[k//l*t%3]-=3*l*v
        assert all(n>=0 and n%(3*k)==0 for n in a)
        cycles+=[(k,t,n//(3*k)) for t,n in enumerate(a) if n]
        if sum(l*v for l,t,v in cycles)==40:return cycles
    raise ValueError('Incomplete')
if __name__=='__main__':
    d=Path(__file__).resolve().parent
    lib=Path(sys.argv[1]) if len(sys.argv)>1 else d/'OrbitSieve.py'
    s=spec_from_file_location('two',lib);two=module_from_spec(s);s.loader.exec_module(two)
    for p in [7,11,13,17,19,37]:
        print(p,*(','.join(map(str,t)) for t in replay(two,p)),flush=True)
