"""Check Frobenius witnesses and count elements avoiding fixed points of periods 1,2,3."""
from fractions import Fraction
from math import factorial, lcm
from pathlib import Path
import importlib.util, subprocess, sys

def verify(path, two_path):
    spec=importlib.util.spec_from_file_location("two",two_path)
    two=importlib.util.module_from_spec(spec);spec.loader.exec_module(two)
    rows={int((parts:=line.split())[0]):[tuple(map(int,x.split(','))) for x in parts[1:]]
          for line in path.read_text().splitlines()}
    witnesses={};basis=[];independent=[]
    for p,cs in rows.items():
        assert sum(k*v for k,t,v in cs)==40
        if cs[0][0]==40:witnesses.setdefault('40-cycle',(p,cs))
        if any(k in (23,29,31,37) for k,t,v in cs):witnesses.setdefault('large prime cycle',(p,cs))
        L=lcm(*(k for k,t,v in cs))
        vector=[(L//k*t)%3 for k,t,v in cs for _ in range(k*v)]
        if len(set(vector))>1 and sum(vector)%3:
            witnesses.setdefault('nonconstant rotation with nonzero sum',(p,cs,[(a,vector.count(a)) for a in range(3)]))
        small=two.row(p)
        if small:
            bits=[two.signbit(z) for z in small]+[int(p%5 in (2,3)),sum((k-1)*v for k,t,v in cs)%2]
            if two.rankadd(basis,sum(t<<j for j,t in enumerate(bits))):
                independent.append((p,bits))
        if len(witnesses)==3 and len(independent)==5:break
    assert len(witnesses)==3 and len(independent)==5
    for a,b in witnesses.items():print(a,b)
    print('independent quadratic characters',independent)
    frac=lambda m,n:sum(Fraction((-1)**j,m**j*factorial(j)) for j in range(n+1))
    den=Fraction(3,4)*frac(1,5)*frac(2,10)*frac(3,40)
    print('upper density',den,float(den))
    return den

if __name__=='__main__':
    folder=Path(__file__).resolve().parent
    two=Path(sys.argv[2]) if len(sys.argv)>2 else folder/'OrbitSieve.py'
    verify(Path(sys.argv[1]) if len(sys.argv)>1 else folder/'profiles.txt',two)
