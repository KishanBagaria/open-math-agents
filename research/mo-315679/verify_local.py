"""Compare the exact local sieve distribution to direct CRT enumeration."""
from collections import Counter
from math import gcd, prod


def local_distribution(auxiliary_primes):
    """Integer counts for the number of detected divisors in a unit pair."""
    counts = {0: 1}
    for ell in auxiliary_primes:
        following = Counter()
        hits = 0 if ell == 2 else ell - 1
        total = (ell - 1) ** 2
        for k, value in counts.items():
            following[k] += value * (total - hits)
            if hits:
                following[k + 1] += value * hits
        counts = following
    return counts


for primes in [(2, 3, 5), (2, 3, 5, 7), (2, 3, 5, 7, 11)]:
    modulus = prod(primes)
    units = [n for n in range(modulus) if gcd(n, modulus) == 1]
    direct = Counter(sum((a * b - 2) % ell == 0 for ell in primes)
                     for a in units for b in units)
    predicted = local_distribution(primes)
    assert direct == predicted
    assert sum(direct.values()) == len(units) ** 2
    print(f'Q={modulus}, unit pairs={len(units)**2}, multiplicity counts={sorted(direct.items())}')
