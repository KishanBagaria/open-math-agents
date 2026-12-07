"""Exact digit-only square and perfect-power obstructions for central trinomials."""
from math import comb

def digits3(x):
    digits=[]
    while x:
        x,r=divmod(x,3)
        digits.append(r)
    return digits

def trimmed(x):
    digits=digits3(x)
    valuation=next(i for i,d in enumerate(digits) if d)
    return valuation,int(digits[valuation]==2)

def factor_information(n):
    assert n>0
    m=n-1
    dm=digits3(m)
    twice=digits3(2*m)
    carries=(2*sum(dm)-sum(twice))//2
    vp_plus,negative_plus=trimmed(n+1)
    vp_n,negative_n=trimmed(n)
    return carries+vp_plus-vp_n,(carries+twice.count(2)+negative_plus+negative_n)%2

def status(n):
    valuation,unit_sign=factor_information(n)
    binary=(n//2).bit_count()%2
    if valuation==1 or (valuation==2 and (unit_sign!=n%2 or binary)):
        return 'all exponents excluded'
    if valuation==2:
        return 'normalized square only'
    return 'only odd exponents remain' if binary else 'undecided'

if __name__=='__main__':
    for n in range(1,2001):
        D=(n+1)*(comb(2*n-2,n-1)//n)
        val=0
        while D%3==0:
            D//=3
            val+=1
        assert factor_information(n)==(val,int(D%3==2))
    a,b=1,1
    for n in range(2,10001):
        a,b=b,((2*n-1)*b+3*(n-1)*a)//n
        v=b%27
        excluded=v%3==0 and (v%9!=0 or v==18 or (v==9 and (n//2).bit_count()%2))
        assert (status(n)=='all exponents excluded')==excluded
    print('PASS: 2,000 exact Catalan valuations and signs; 9,999 full trinomial cross-checks.')
