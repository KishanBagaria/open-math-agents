"""Independent affine point enumeration over Z/mZ and prime-field root counts."""
from collections import Counter
from math import isqrt
import argparse


def direct(modulus):
    def powers(exponent):
        return Counter(pow(i, exponent, modulus) for i in range(modulus))
    squares, cubes, fourths = map(powers, (2, 3, 4))
    return sum(n * k * cubes[(y + t + 1) % modulus]
               for y, n in squares.items() for t, k in fourths.items())


def trace(p):
    def legendre(n):
        return 1 if pow(n % p, (p - 1) // 2, p) == 1 else -1

    def h(v):
        return (v**4 + 24*v*v - 48) % p
    return (legendre(-1) + legendre(3)
            + sum(h(x*x) == 0 for x in range(p))
            - sum(h(x) == 0 for x in range(p)))


def main(limit):
    classes = {}
    checked = 0
    for p in range(5, limit + 1):
        if any(p % d == 0 for d in range(2, isqrt(p) + 1)):
            continue
        t = trace(p)
        count = direct(p)
        assert count == p*p + p*t, (p, t, count)
        classes.setdefault(t, p)
        checked += 1
    for p, top in [(2, 9), (3, 6), (5, 3), (7, 3), (11, 2), (13, 2), (17, 2)]:
        for k in range(1, top + 1):
            m = p**k
            if p == 2:
                expected = 4 if k == 1 else m*m//2
            elif p == 3:
                expected = 9 if k == 1 else 11*(m//3)**2
            else:
                expected = (m//p)**2 * (p*p + p*trace(p))
            assert direct(m) == expected, (p, k, direct(m), expected)
    assert direct(1) == 1
    print('Checked', checked, 'good primes through', limit, 'and 27 prime powers.')
    print('First prime checked with each trace:', dict(sorted(classes.items())))


if __name__ == '__main__':
    parser = argparse.ArgumentParser()
    parser.add_argument('--limit', type=int, default=1000)
    main(parser.parse_args().limit)
