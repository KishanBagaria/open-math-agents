"""Exact GF(2) arithmetic and Lucas–Lehmer certificates for selected periods."""
from math import isqrt

# Bit i is the coefficient of X^i. Squaring inserts one zero between bits.
SQUARE = tuple(sum(((n >> i) & 1) << (2*i) for i in range(8)) for n in range(256))


def mod_trinomial(x, m, tap):
    mask = (1 << m)-1
    while x >> m:
        high = x >> m
        x = (x & mask) ^ high ^ (high << tap)
    return x


def square(x, m, tap):
    packed = b''.join(SQUARE[n].to_bytes(2, 'little') for n in x.to_bytes((x.bit_length()+7)//8, 'little'))
    return mod_trinomial(int.from_bytes(packed, 'little'), m, tap)


def certified(m, tap):
    assert m >= 2 and all(m % j for j in range(2, isqrt(m)+1))
    assert 0<tap<m and tap & (tap-1)==0
    # Since m is prime, Rabin's criterion needs only X^(2^m)=X and
    # gcd(X²-X,f)=1. The latter follows from f(0)=f(1)=1.
    x=2
    for _ in range(m): x=square(x,m,tap)
    if x != 2: return False
    # Then 2^m-1 prime ensures every root !=0,1 has full order.
    N=2**m-1
    s=4
    for _ in range(m-2): s=(s*s-2)%N
    return m==2 or s==0


if __name__=='__main__':
    for m,tap in [(3,1),(7,1),(127,1),(521,32),(607,2),(1279,1)]:
        print(f'm={m} a={tap} b={m-tap}:',certified(m,tap))
