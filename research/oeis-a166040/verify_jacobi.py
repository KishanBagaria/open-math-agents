"""Check all available parity data and bound the Euler product using decimal arithmetic."""
from decimal import Decimal, getcontext
from pathlib import Path
from math import isqrt
import sys

getcontext().prec = 46
Y = 1_000_000
sieve = bytearray(b'\x01') * (Y + 1)
sieve[:2] = b'\x00\x00'
for p in range(2,isqrt(Y)+1):
    if sieve[p]:
        sieve[p*p::p] = bytes((Y-p*p)//p + 1)
primes = [p for p in range(3,Y+1,2) if sieve[p]]
v = Decimal(1)/2
for p in primes:
    v *= 1 - Decimal(1)/(2*p*(p+1))
print('density between', v - Decimal(1)/(4*(Y+1)), 'and',v)
if len(sys.argv) > 1:
    data = [tuple(map(int,line.split())) for line in Path(sys.argv[1]).read_text().splitlines()
            if line.strip() and line.strip()[0].isdigit()]
    assert data
    N = 2*data[-1][0]+1
    if N >= Y*Y: raise ValueError('raise sieve limit')
    obstructed = bytearray(N+1)
    for p in primes:
        if p*p>N: break
        e = p*p
        while e<=N:
            for u in range(1,N//e+1,2):
                if u%4==3 and pow(-u%p,(p-1)//2,p)==1:
                    obstructed[e*u]=1
            e *= p*p
    assert all((n%2==1 and not obstructed[2*n+1])==bool(a%2) for n,a in data)
    print('verified',len(data),'terms through n =',data[-1][0], '; odd outputs:', sum(a%2 for n,a in data))
