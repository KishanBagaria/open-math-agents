"""Exact corollaries using the upper singular mean enclosure in LocalMean.py."""
from fractions import Fraction
from math import prod,isqrt

def prime(p):
    return p>1 and all(p%i for i in range(2,isqrt(p)+1))
# Each omitted factor is strictly between zero and one.
twin_upper=prod(1-Fraction(1,(p-1)**2) for p in range(3,5001) if prime(p))
mean_upper=Fraction(142730179,10**8)
coefficient=64*twin_upper*mean_upper
assert coefficient < Fraction(6031,100)
assert 1-coefficient/128 > Fraction(528,1000)
assert 1/coefficient > Fraction(1658,100000)
print('64 C2 M < 60.31; lower density > 0.528 at scale 1/128; limsup > 0.01658.')
