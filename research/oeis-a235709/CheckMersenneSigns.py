"""Check the local sign counts and prime witnesses using only the standard library."""
from collections import Counter
from math import gcd, isqrt, prod


def jacobi(a, n):
    sign = 1
    a %= n
    while a:
        while a % 2 == 0:
            a //= 2
            if n % 8 in (3, 5):
                sign = -sign
        if a % 4 == n % 4 == 3:
            sign = -sign
        a, n = n % a, a
    return sign if n == 1 else 0


def primes(limit):
    sieve = bytearray([1]) * (limit + 1)
    sieve[:2] = b'\0\0'
    for p in range(2, isqrt(limit) + 1):
        if sieve[p]:
            sieve[p*p::p] = bytes(1 + (limit - p*p) // p)
    return [p for p in range(limit + 1) if sieve[p]]


def main():
    exponents = [2, 3, 5, 7, 11]
    moduli = [2**q - 1 for q in exponents]
    for m in moduli:
        vals = Counter(jacobi(u, m) for u in range(m) if gcd(u, m) == 1)
        assert vals[1] == vals[-1] and len(vals) == 2
    Q = 4 * prod(moduli[:4])
    def pattern(u):
        return tuple((1 if u % 4 == 1 else -1) * jacobi(u, m) for m in moduli[:4])
    hist = Counter(pattern(u) for u in range(Q) if gcd(u, Q) == 1)
    assert len(hist) == 16 and set(hist.values()) == {5670}
    print(f'modulus {Q}: all {len(hist)} sign vectors occupy 5670 unit classes each')
    ps = primes(100000)
    first = {}
    for p in ps:
        if p <= 11:
            continue
        sym = []
        for m in moduli:
            a = pow(m, (p - 1) // 2, p)
            euler = -1 if a == p-1 else a
            assert euler == (1 if p % 4 == 1 else -1) * jacobi(p, m)
            sym.append(euler)
        if 1 in sym:
            first.setdefault(exponents[sym.index(1)], p)
    print('First p>11 with each of the first five least witnesses:', sorted(first.items()))
    assert len(first) == 5


if __name__ == '__main__':
    main()
