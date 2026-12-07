"""Independent certificate replay using exact central trinomial integers."""
from math import gcd, isqrt, prod
from fractions import Fraction
from pathlib import Path
def is_prime(n):
    return n>1 and all(n%i for i in range(2,isqrt(n)+1))
def verify(path):
    rows=[tuple(map(int,line.split())) for line in path.read_text().splitlines()]
    assert len(rows)==719 and len(set(p for p,i,g in rows))==len(rows)
    T=[1,1]
    for n in range(1,9999):
        val,rem=divmod((2*n+1)*T[-1]+3*n*T[-2],n+1)
        assert rem==0
        T.append(val)
    for p,i,g in rows:
        assert 5<=p<=10000 and is_prime(p) and 0<=i<p
        assert all(T[j]%p for j in range(p)) and T[i]%p==g
        # Determine the order by the definition, independently of the
        # factorization test used to generate the candidate certificate.
        r=g;order=1
        while r!=1:
            assert order<p-1
            r=r*g%p;order+=1
        assert order==p-1
    qlist=[q for q in range(2,32) if is_prime(q)]
    counts=[sum((p-1)%q==0 for p,i,g in rows) for q in qlist]
    assert counts==[719,361,181,118,78,64,38,43,33,24,24]
    frac=1-prod(1-Fraction(1,q**k) for q,k in zip(qlist,counts))
    assert 95<frac*10**37<97 and frac*10**35<1
    print('719 prime tables and primitive digit witnesses checked with exact coefficients.')
    print('Exact union proportion lies strictly between 9.5e-36 and 9.7e-36.')
if __name__=='__main__':verify(Path(__file__).with_name('PrimeDigitRows.txt'))
