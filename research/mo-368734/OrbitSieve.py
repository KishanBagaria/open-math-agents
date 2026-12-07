"""Certify Frobenius permutations by modular gcds of X^(p^j)-X."""
from math import comb, factorial, isqrt, lcm
from fractions import Fraction

X = [0,1]
Q = [3,-1,0,0,0,1]
R = [-9,18,-9,0,0,-33,8,0,0,0,1]

def trim(a):
    while a and a[-1] == 0:
        a.pop()
    return a

def difference(a,b,p):
    return trim([((a[i] if i<len(a) else 0)-(b[i] if i<len(b) else 0))%p
                 for i in range(max(len(a),len(b)))])

def quotient(a,b,p):
    a=trim([x%p for x in a])
    out=[0]*max(0,len(a)-len(b)+1)
    v=pow(b[-1],-1,p)
    while len(a)>=len(b):
        k=len(a)-len(b)
        out[k]=t=a[-1]*v%p
        for j,x in enumerate(b): a[k+j]=(a[k+j]-t*x)%p
        trim(a)
    return trim(out),a

def product(a,b,m,p):
    c=[0]*(len(a)+len(b))
    for i,x in enumerate(a):
        for j,y in enumerate(b): c[i+j]+=x*y
    return quotient(c,m,p)[1]

def fpow(a,n,m,p):
    out=[1]
    while n:
        if n%2: out=product(out,a,m,p)
        a=product(a,a,m,p); n//=2
    return out

def gcd(a,b,p):
    while b: a,b=b,quotient(a,b,p)[1]
    return a

def degrees(f,p):
    f=trim([x%p for x in f])
    derivative=trim([i*f[i]%p for i in range(1,len(f))])
    if len(gcd(f,derivative,p))!=1: return None
    found=[]; qx=X
    for k in range(1,len(f)):
        qx=fpow(qx,p,f,p)
        fixed=len(gcd(f,difference(qx,X,p),p))-1
        new=fixed-sum(d for d in found if k%d==0)
        assert new%k==0 and new>=0
        found += [k]*(new//k)
        if sum(found)==len(f)-1: return found
    raise ArithmeticError

def dynatomic(p):
    twice=[0]*26
    for j in range(6): twice[5*j]=comb(5,j)*3**(5-j)
    twice[0]+=3;twice[1]-=1
    g,r=quotient(twice,Q,p)
    assert not r
    return g

def row(p):
    twos=dynatomic(p)
    if len(gcd([x%p for x in Q],twos,p))!=1: return None
    fs=[degrees(f,p) for f in [Q,R,twos]]
    return None if any(a is None for a in fs) else fs

def signbit(f):return sum(k-1 for k in f)%2

def rankadd(basis,mask):
    for v in sorted(basis,reverse=True):mask=min(mask,mask^v)
    if mask:basis.append(mask)
    return bool(mask)

def test():
    witnesses={}; basis=[]; signed=[]
    for p in range(7,5000,2):
        if any(p%j==0 for j in range(2,isqrt(p)+1)):continue
        a=row(p)
        if a is None:continue
        q,r,d=a
        pred={'quintic 5-cycle':q==[5], 'quintic transposition':q.count(2)==1 and all(k==2 or k%2 for k in q),
              'decic 10-cycle':r==[10], 'decic 7-cycle':7 in r,
              'one pair flip':all(k%2 for k in r) and [k for k in d if k%2==0]==[2]}
        for key,val in pred.items():
            if val and key not in witnesses:witnesses[key]=(p,a)
        bits=[signbit(z) for z in a]+[int(p%5 in (2,3))]
        if rankadd(basis,sum(bit<<i for i,bit in enumerate(bits))):signed.append((p,bits,a))
        if len(witnesses)==5 and len(basis)==4:break
    assert len(witnesses)==5 and len(basis)==4
    for key,(p,a) in witnesses.items():print(key,p,*a)
    for p,bits,a in signed:print('quadratic independence',p,bits,*a)
    paired=sum(Fraction((-1)**j,2**j*factorial(j)) for j in range(11))
    bound=Fraction(3,4)*Fraction(44,120)*paired
    print('two-cycle-free',paired,'density upper bound',bound,float(bound))

if __name__=='__main__': test()
