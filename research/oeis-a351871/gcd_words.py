"""Decide whether a finite list occurs as consecutive gcds in OEIS A351871.

Example: python3 A351871GcdWords.py 1 3 2 1 --minimum 100
Add --decide-only to skip seed construction. An empty list is also admissible.
"""

from argparse import ArgumentParser
from math import gcd, isqrt, prod


def factor(n):
    exponents = {}
    p = 2
    while p * p <= n:
        while n % p == 0:
            exponents[p] = exponents.get(p, 0) + 1
            n //= p
        p = 3 if p == 2 else p + 2
    if n > 1:
        exponents[n] = 1
    return exponents


def backwards(word, penultimate, last, modulus=None):
    terms = [last, penultimate]
    for d in reversed(word):
        value = d * (terms[-2] - d) - terms[-1]
        terms.append(value if modulus is None else value % modulus)
    return terms[::-1]


def endpoints(word, p, exponents):
    modulus = p ** (1 + max(exponents))
    divisors = [p**e for e in exponents]
    for x in range(modulus):
        for y in range(modulus):
            terms = backwards(word, x, y, modulus)
            if all(a % d == 0 and b % d == 0 and (a % (p*d) or b % (p*d))
                   for a, b, d in zip(terms, terms[1:], divisors)):
                return modulus, x, y
    return None


def local_checks(word, construction):
    if any(d < 1 for d in word):
        raise ValueError("each gcd must be a positive integer")
    powers = [factor(d) for d in word]
    primes = set().union(*powers)
    limit = len(word) if construction else isqrt(len(word))
    primes.update(p for p in range(2, limit + 1) if factor(p) == {p: 1})
    for p in sorted(primes):
        yield endpoints(word, p, [exps.get(p, 0) for exps in powers])


def admissible(word):
    return all(result is not None for result in local_checks(word, False))


def combine(x, m, y, n):
    return x + m * ((y - x) * pow(m, -1, n) % n)


def realize(word, minimum=1):
    """Return positive seeds at least minimum, or None for an impossible word."""
    if minimum < 1:
        raise ValueError("minimum must be positive")
    if not word:
        return minimum, minimum

    x, y, modulus = 0, 0, 1
    for result in local_checks(word, True):
        if result is None:
            return None
        n, a, b = result
        x, y = combine(x, modulus, a, n), combine(y, modulus, b, n)
        modulus *= n

    total = prod(word)
    slopes = [total, total]
    for d in word:
        slope, remainder = divmod(slopes[-1] + slopes[-2], d)
        assert remainder == 0
        slopes.append(slope)

    # At most two points on this parabola are lost to each determinant line.
    for k in range(2 * len(word) + 1):
        base = backwards(word, x + modulus * k, y + modulus * k * k)
        if all(a * v != b * u for a, b, u, v in
               zip(base[:len(word)], base[1:], slopes, slopes[1:])):
            break
    else:
        raise ArithmeticError("could not avoid a determinant line")

    # Translating by a multiple of the endpoint modulus preserves all local tests.
    # Only prime divisors of the nonzero determinants can give an extra gcd.
    # The sieve proof guarantees a successful translation. Direct testing avoids
    # factoring the determinants, which can be much larger than the inputs.
    increments = [modulus * slope for slope in slopes]
    k = max(0, max((minimum - a + step - 1) // step for a, step in zip(base, increments)))
    while True:
        terms = [a + k * step for a, step in zip(base, increments)]
        if all(gcd(a, b) == d for a, b, d in zip(terms, terms[1:], word)):
            assert all(c == d + (a + b) // d for a, b, c, d in zip(terms, terms[1:], terms[2:], word))
            return terms[0], terms[1]
        k += 1


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("gcds", nargs="*", type=int)
    parser.add_argument("--minimum", type=int, default=1)
    parser.add_argument("--decide-only", action="store_true")
    args = parser.parse_args()
    if args.minimum < 1 or any(d < 1 for d in args.gcds):
        parser.error("the gcds and minimum must be positive")
    if args.decide_only:
        print("admissible" if admissible(args.gcds) else "impossible")
    else:
        seeds = realize(args.gcds, args.minimum)
        print("impossible" if seeds is None else f"x = {seeds[0]}, y = {seeds[1]}")
