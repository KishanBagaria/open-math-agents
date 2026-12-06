"""Exact CRT arithmetic and denominator-aware checks of the ternary obstruction."""
from fractions import Fraction
from math import factorial, isqrt
from pathlib import Path

def primes_upto(B):
    return [p for p in range(2,B+1) if all(p%t for t in range(2,isqrt(p)+1))]

def survival_density():
    rows=[tuple(map(int,line.split())) for line in Path(__file__).with_name('sieve1500.txt').read_text().splitlines()]
    assert [p for p,_ in rows]==primes_upto(1499)
    bound=Fraction(1)
    for p,count in rows:
        assert 0<=count<=p*p
        bound*=Fraction(p*p-count,p*p)
    enhanced=bound*Fraction(63,64)
    assert bound<Fraction(349,10**17) and enhanced<Fraction(344,10**17)
    print(f'Finite-prime density {float(bound):.17g}; with ternary refinement {float(enhanced):.17g}')

def verify_first_failure(k):
    N=(3**(k+2)-3)//2
    # The initial term is divisible by the non-ternary part of N!,
    # while its unit in base 3 is one.
    modulus=factorial(N)
    odd=modulus
    while odd%3==0:
        odd//=3
    a=3**k*odd*pow(odd,-1,3)
    assert a%3**(k+1)==3**k
    x=a%modulus
    for n in range(1,N+1):
        if x*x%n:
            assert n==N and (x*x)%3
            return n
        modulus//=n
        x=(x+x*x//n)%modulus
    raise AssertionError('Missing failure')

if __name__=='__main__':
    survival_density()
    print('Exact first integer failures at',*(verify_first_failure(k) for k in range(5)))
