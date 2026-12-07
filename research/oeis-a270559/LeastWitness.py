"""Build and verify an A270559 witness of prescribed least absolute size."""
from argparse import ArgumentParser
from math import isqrt, prod


def quartic(x):
    return x**4 + x**3


def fresh_prime(taken, difference):
    p = 5
    while True:
        if (p % 8 in (5, 7) and p not in taken and difference % p
                and all(p % q for q in range(2, isqrt(p) + 1))):
            return p
        p += 2


def unit_norm(target, p):
    """Find A²+8Y²=target modulo p² by lifting a nonsingular solution."""
    squares = {a*a % p: a for a in range(p)}
    for y in range(p):
        a = squares.get((target - 8*y*y) % p)
        if a is None:
            continue
        error = (target - a*a - 8*y*y) // p
        if a:
            a += p * (error * pow(2*a, -1, p) % p)
        else:
            assert y
            y += p * (error * pow(16*y, -1, p) % p)
        assert (a*a + 8*y*y - target) % (p*p) == 0
        return y, (a-1) * pow(2, -1, p*p) % (p*p)
    raise AssertionError("nonzero finite-field target should be a norm")


def crt(residues, moduli):
    modulus = prod(moduli)
    return sum(a * (modulus // d) * pow(modulus // d, -1, d)
               for a, d in zip(residues, moduli, strict=True)) % modulus


def least_witness(b):
    assert b > 0
    offsets = sorted({quartic(x) for x in range(-b+1, b)})
    final = quartic(b)
    primes, y_values, z_values = [], [], []
    for s in offsets:
        p = fresh_prime(primes, final - s)
        blocked_residue = s + (p*p-1)//8 + p
        target = 8*(blocked_residue-final)+1
        assert target % p
        y, z = unit_norm(target, p)
        primes.append(p)
        y_values.append(y)
        z_values.append(z)
    moduli = [p*p for p in primes]
    modulus = prod(moduli)
    y = modulus + crt(y_values, moduli)
    z = crt(z_values, moduli) or modulus
    n = final + y*y + z*(z+1)//2
    for s, p in zip(offsets, primes, strict=True):
        h = 8*(n-s)+1
        assert h % p == 0 and h % (p*p) != 0
    return n, y, z, primes


if __name__ == "__main__":
    parser = ArgumentParser()
    parser.add_argument("B", type=int, nargs="+")
    for bound in parser.parse_args().B:
        n, y, z, primes = least_witness(bound)
        print(f"B={bound} n={n} y={y} z={z} obstructing_primes={primes}")
