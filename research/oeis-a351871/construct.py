"""Construct A351871 starting values with adjacent gcds 1, d, ..., d.

Run with Python 3.8+ and two positive arguments, for example
    python3 A351871-GcdBlocks.py 2 8
Use --minimum to require both starting values to exceed a given floor (inclusive).
"""

from argparse import ArgumentParser
from math import gcd


def small_primes(limit):
    primes = []
    for candidate in range(2, limit + 1):
        if all(candidate % p for p in primes if p * p <= candidate):
            primes.append(candidate)
    return primes


def prime_factors(number):
    factors = []
    divisor = 2
    while divisor * divisor <= number:
        if number % divisor == 0:
            factors.append(divisor)
            while number % divisor == 0:
                number //= divisor
        divisor = 3 if divisor == 2 else divisor + 2
    if number > 1:
        factors.append(number)
    return factors


def crt(residues):
    """Return the simultaneous residue and product of the distinct primes."""
    value, modulus = 0, 1
    for prime, residue in residues:
        step = (residue - value) * pow(modulus, -1, prime) % prime
        value += modulus * step
        modulus *= prime
    return value, modulus


def reverse_block(d, length, last, penultimate):
    terms = [last, penultimate]
    for _ in range(length):
        terms.append(d * terms[-2] - terms[-1] - d)
    return terms[::-1]


def slopes(d, length):
    result = [d**length, 2 * d**length]
    for _ in range(length):
        quotient, remainder = divmod(result[-1] + result[-2], d)
        assert remainder == 0
        result.append(quotient)
    return result


def gcd_word(x, y, length):
    word = []
    for _ in range(length):
        g = gcd(x, y)
        word.append(g)
        x, y = y, g + (x + y) // g
    return word


def construct(d, length, minimum=1):
    """Return two seeds at least minimum, with gcd word [1] + [d] * length."""
    if min(d, length, minimum) < 1:
        raise ValueError("d, length, and minimum must be positive")

    direction = slopes(d, length)
    primes = sorted(set(small_primes(length + 3)) | set(prime_factors(d)))
    last_residues, penultimate_residues = [], []
    for p in primes:
        if d % p == 0 or (p == 3 and d % p == 2):
            last, penultimate = 1, 1
        elif (d - 2) % p:
            last = penultimate = d * pow(d - 2, -1, p) % p
        else:
            slope = -2 * pow(3, -1, p) % p
            last = (1 - (length + 1) * slope) % p
            penultimate = (last + slope) % p
        last_residues.append((p, last))
        penultimate_residues.append((p, penultimate))

    last, modulus = crt(last_residues)
    penultimate, _ = crt(penultimate_residues)

    # Each determinant-zero line meets this parabola at most twice.
    for h in range(2 * (length + 1) + 1):
        u = reverse_block(d, length, last + modulus * h, penultimate + modulus * h * h)
        intercepts = [d * (u[1] - u[0]) - 1] + [d * value for value in u]
        directions = [d * (direction[1] - direction[0])] + [d * v for v in direction]
        # Keep the initial row at full scale. Divide each later row by d.
        rows = [(intercepts[0], intercepts[1], directions[0], directions[1])]
        rows.extend((u[i], u[i + 1], direction[i], direction[i + 1]) for i in range(length))
        if all(a * s != b * r for a, b, r, s in rows):
            break
    else:
        raise ArithmeticError("no admissible terminal pair found")

    # All directions are positive. Start where every term exceeds the floor.
    steps = [modulus * v for v in directions]
    k = max(0, max((minimum - a + step - 1) // step for a, step in zip(intercepts, steps)))
    while True:
        t = modulus * k
        if all(gcd(a + t * r, b + t * s) == 1 for a, b, r, s in rows):
            x = intercepts[0] + t * directions[0]
            y = intercepts[1] + t * directions[1]
            assert min(x, y) >= minimum
            assert gcd_word(x, y, length + 1) == [1] + [d] * length
            return x, y
        k += 1


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("d", type=int)
    parser.add_argument("length", type=int)
    parser.add_argument("--minimum", type=int, default=1)
    args = parser.parse_args()
    if min(args.d, args.length, args.minimum) < 1:
        parser.error("all three integers must be positive")
    x, y = construct(args.d, args.length, args.minimum)
    print("x =", x)
    print("y =", y)
    print("gcds =", gcd_word(x, y, args.length + 1))
