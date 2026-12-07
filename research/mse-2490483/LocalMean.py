"""Enclose the mean local correction using integer convolution and rational bounds."""
from fractions import Fraction
from math import isqrt
from struct import pack, unpack

def primes(u):
    flag=bytearray(b'\x01')*(u+1);flag[0:2]=b'\x00\x00'
    for p in range(2,isqrt(u)+1):
        if flag[p]:flag[p*p::p]=b'\0'*len(flag[p*p::p])
    return [i for i in range(2,u+1) if flag[i]]

def power_counts(p,e):
    counts=[0]*p
    for x in range(1,p): counts[pow(x,e,p)]+=1
    return counts

def pair(p,a,b):
    # Base 2^32 exceeds the sum of all coefficients, so no carries are possible.
    assert (p-1)**2<2**32
    encode=lambda c:int.from_bytes(pack('<'+'I'*p,*c),'little')
    v=encode(power_counts(p,a))*encode(power_counts(p,b))
    cs=unpack('<'+'I'*(2*p),v.to_bytes(8*p,'little'))
    return [cs[i]+cs[i+p] for i in range(p)]

def local_solutions(p):
    u,v=pair(p,2,3),pair(p,4,5)
    assert sum(u)==sum(v)==(p-1)**2
    return sum(u[j]*v[-j%p] for j in range(p))

def enclose(y=5000,z=1000000,scale=10**13):
    primeslist=primes(z); prod=Fraction(1);large=0
    for p in primeslist:
        if p<3:continue
        if p<=y:
            c=local_solutions(p)
            assert c<=2*(p-1)**3
            if p<=19:
                brute=sum((a*a+b**3+c0**4+d**5)%p==0 for a in range(1,p) for b in range(1,p) for c0 in range(1,p) for d in range(1,p))
                assert c==brute
            prod*=1+Fraction(c,(p-1)**4*(p-2))
        else:
            D=(p-1)*(p-2);large+=(2*scale+D-1)//D
    # log(tail) <= sum_{p>y} 2/((p-1)(p-2)); telescope over all integers > z.
    logtail=Fraction(large,scale)+Fraction(2,z-1)
    assert 0<logtail<1
    upper=prod/(1-logtail)
    unit=10**8
    print('product through',y,'between',prod*unit//1,'and',prod*unit//1+1,'in units of',f'1/{unit}')
    print('full mean between',prod*unit//1,'and',-((-upper*unit)//1),'in units of',f'1/{unit}')
    twin=Fraction(1)
    for q in primeslist:
        if 2<q<=y:twin*=1-Fraction(1,(q-1)**2)
    coefficient=4096*upper*twin
    assert 1-coefficient*Fraction(1,10)**4 > Fraction(614,1000)
    assert coefficient*Fraction(12687,100000)**4 < 1
    print('certified density > 0.614 at scale 0.1; certified limsup > 0.12687')

if __name__=='__main__':enclose()
