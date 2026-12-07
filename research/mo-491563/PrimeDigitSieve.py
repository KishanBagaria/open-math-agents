"""Finite certificates for power-residue densities of central trinomial coefficients."""
from fractions import Fraction
from math import prod, gcd, isqrt, log10
from argparse import ArgumentParser

def primes(n):
    sieve=bytearray([1])*(n+1)
    sieve[:2]=b'\0\0'
    for j in range(2,isqrt(n)+1):
        if sieve[j]:
            sieve[j*j::j]=bytes(1+(n-j*j)//j)
    return [p for p in range(n+1) if sieve[p]]

def factor_primes(n):
    factors=[]; k=2
    while k*k<=n:
        if n%k==0:
            factors.append(k)
            while n%k==0:n//=k
        k+=1
    if n>1:factors.append(n)
    return factors

def certificate(p):
    """Use the integer three-term recurrence reduced modulo p, for 0<=r<p."""
    factors=factor_primes(p-1); inv=[0,1]; x,y=1,1; witness=None
    for j in range(1,p-1):
        inv.append(-((p//(j+1))*inv[p%(j+1)])%p)
        x,y=y,((2*j+1)*y+3*j*x)*inv[-1]%p
        if not y:return None
        if witness is None and all(pow(y,(p-1)//q,p)!=1 for q in factors):
            witness=(j+1,y)
    return witness

def calculate(limit,cutoff):
    accepted={p:c for p in primes(limit) if p>=5 and (c:=certificate(p))}
    exponents=primes(cutoff)
    counts={q:sum((p-1)%q==0 for p in accepted) for q in exponents}
    # Local e-th power events for distinct prime e are independent for each
    # cyclic residue group by the Chinese remainder theorem, and hence jointly.
    denom={q:q**counts[q] for q in exponents}
    union=1-prod(1-Fraction(1,denom[q]) for q in exponents)
    return accepted,counts,union

if __name__=='__main__':
    cli=ArgumentParser(description=__doc__)
    cli.add_argument('--limit',type=int,default=10000)
    cli.add_argument('--cutoff',type=int,default=31)
    cli.add_argument('--rows',action='store_true')
    args=cli.parse_args()
    accepted,counts,union=calculate(args.limit,args.cutoff)
    if args.rows:
        for p,(i,g) in accepted.items():print(p,i,g)
    print('primes with nonzero digits and a primitive digit',len(accepted))
    print('number of independent tests per prime exponent',counts)
    print('log10 of exact union density',log10(union.numerator)-log10(union.denominator))
    print('density less than 10^-30:',union*10**30<1)
