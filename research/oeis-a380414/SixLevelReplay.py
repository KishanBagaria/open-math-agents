"""Independently check the exact six-level image through 100 for A380414."""
from functools import cache
from math import gcd, isqrt, prod

PREFIX = (2, 3, 4, 5, 7, 8)
CAPS = (422, 1098, 976, 1971, 2048, 222)
IMAGE = {4, 6, 8, 12, 16, 18, 20, 22, 24, 28, 30, 32, 36, 40, 42, 48,
         52, 54, 60, 64, 72, 80, 88, 92, 96, 100}


@cache
def phi(n):
    return sum(gcd(n, k) == 1 for k in range(n))


def prime(n):
    return n >= 2 and all(n % k for k in range(2, isqrt(n) + 1))


def upper_bound(t):
    if t == 0:
        return 0
    possible = [p for p in range(2, t + 2) if t % (p - 1) == 0 and prime(p)]
    return t * prod(possible) // prod(p - 1 for p in possible)


def prefix_value(z):
    for p in reversed(PREFIX):
        z = phi(p + z)
    return z


def main():
    forbidden = set(range(2, 101, 2)) - IMAGE
    for p, bound in zip(PREFIX, CAPS, strict=True):
        assert max(map(upper_bound, forbidden)) == bound
        forbidden = {m - p for m in range(p, bound + 1, 2) if phi(m) in forbidden}
        print(f'After removing {p}: {sorted(forbidden)}')
    assert not forbidden

    witnesses = {}
    for z in range(0, 1747, 2):
        t = prefix_value(z)
        if t <= 100:
            witnesses.setdefault(t, z)
    assert witnesses.keys() == IMAGE
    print('Least even witness for each surviving output:', sorted(witnesses.items()))

    # These outputs occur for Euler's totient alone but fail for the nested sequence.
    nested_only = [44, 46, 56, 58, 66, 70, 78, 82, 84]
    for t in nested_only:
        assert any(phi(m) == t for m in range(2, upper_bound(t) + 1))
    for n, expected in enumerate([1, 2, 2, 4, 4], start=1):
        value = 0
        for p in reversed(PREFIX[:n]):
            value = phi(p + value)
        assert value == expected


if __name__ == '__main__':
    main()
