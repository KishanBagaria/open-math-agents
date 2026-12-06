"""Exact finite comparison for the record positions of OEIS A329733.

Run with Python 3.9 or newer: python3 A329733Verify.py
The proof of the prime lower bounds and the endpoint upper bounds accompanies
this file in A329733RecordPositions.pdf. No sequence table is required.
"""
from bisect import bisect_right
from collections import Counter, defaultdict
from functools import lru_cache
from itertools import combinations
from math import isqrt, prod

LIMIT = 10_000


def primes_through(limit):
    sieve = bytearray([1]) * (limit + 1)
    sieve[:2] = bytes(2)
    for p in range(2, isqrt(limit) + 1):
        if sieve[p]:
            sieve[p*p::p] = bytes((limit - p*p) // p + 1)
    return [p for p in range(limit + 1) if sieve[p]]


PRIMES = primes_through(4 * LIMIT)
PRIME_SET = set(PRIMES)


@lru_cache(maxsize=None)
def factors(n):
    """Prime factorization for positive integers up to 4*LIMIT."""
    if not 1 <= n <= 4 * LIMIT:
        raise ValueError(n)
    exponents = {}
    for p in PRIMES:
        if p * p > n:
            break
        while n % p == 0:
            exponents[p] = exponents.get(p, 0) + 1
            n //= p
    if n > 1:
        exponents[n] = 1
    return exponents


def ceiling_cube_root(n):
    if n == 0:
        return 0
    low, high = 0, 1
    while high**3 < n:
        high *= 2
    while low + 1 < high:
        middle = (low + high) // 2
        if middle**3 < n:
            low = middle
        else:
            high = middle
    return high


def witness(n):
    """Generate a short cube-product set; validate its actual elements."""
    best = [n, 2*n, 4*n]
    complement = prod(p**(-e % 3) for p, e in factors(n).items())
    if complement == 1:
        best = [n]
    else:
        k = ceiling_cube_root((n + complement - 1) // complement)
        partner = complement * k**3
        if n < partner < best[-1]:
            best = [n, partner]

    for r in range(2, isqrt(n) + 1):
        if n % r:
            continue
        s = n // r
        for stride in range(1, 38):
            if (r + 2) * (s + 2*stride) >= best[-1]:
                break
            grid = sorted({(r+i)*(s+j*stride) for i in range(3) for j in range(3)})
            if len(grid) == 9:
                best = grid
                break
    value = prod(best)
    if best != sorted(set(best)) or best[0] != n or ceiling_cube_root(value)**3 != value:
        raise ArithmeticError(('invalid witness', n, best))
    return best


def prime_lower_exponent(p):
    """Signed valuation toggles on the t-smooth part of the open interval."""
    full = max(0, 2*p - 1 - 2*bisect_right(PRIMES, 3*p))
    if p > 1100:
        return full
    largest = Counter(max(factors(i)) for i in range(p+1, 3*p))
    used, best = 0, full
    for prime_count, q in enumerate(PRIMES, 1):
        if q > 3*p:
            break
        used += largest[q]
        best = max(best, used - 2*prime_count)
    return best


def possible_positions(n, endpoint):
    """Eliminate positions forbidden in every cube subset of this window."""
    active = {k: factors(k) for k in range(n, endpoint + 1)}
    while True:
        rows = defaultdict(list)
        for k, fact in active.items():
            for p, exponent in fact.items():
                if exponent % 3:
                    rows[p].append((k, exponent % 3))
        drops = set()
        for row in rows.values():
            if len(row) <= 2 and len({e for k, e in row}) == 1:
                drops.update(k for k, e in row)
        if not drops:
            if n not in active:
                raise ArithmeticError(('lost a mandatory position', n))
            return active
        for k in drops:
            del active[k]


def exact_count(n):
    """Find the first attainable endpoint and its count using residue vectors."""
    active = possible_positions(n, witness(n)[-1])
    coords = sorted({p for fact in active.values() for p, e in fact.items() if e % 3})
    def vector(fact):
        return tuple(fact.get(p, 0) % 3 for p in coords)

    zero = (0,) * len(coords)
    counts = {vector(active[n]): 1}
    if zero in counts:
        return n, 1
    for k in sorted(active):
        if k == n:
            continue
        row = vector(active[k])
        opposite = tuple(-x % 3 for x in row)
        if opposite in counts:
            return k, counts[opposite]
        new_counts = counts.copy()
        for old, multiplicity in counts.items():
            total = tuple((a+b) % 3 for a, b in zip(old, row))
            new_counts[total] = new_counts.get(total, 0) + multiplicity
        counts = new_counts
    raise ArithmeticError(('verified witness was unavailable', n))


def brute_force(n):
    """Independent enumeration for the first starts, including zero."""
    for m in range(n, 4*n+1):
        ends = {n, m}
        count = 0
        interior = range(n+1, m)
        for size in range(len(interior)+1):
            for middle in combinations(interior, size):
                value = prod(ends) * prod(middle)
                count += ceiling_cube_root(value)**3 == value
        if count:
            return m, count
    raise ArithmeticError(n)


def main():
    for n in range(11):
        result = brute_force(n)
        expected = (0, 1) if n == 0 else exact_count(n)
        if result != expected or (n <= 2 and result[1] != 1):
            raise ArithmeticError(('small cross-check', n, result, expected))

    tally = Counter()
    best, earlier = -1, None
    print('Exact residual comparisons')
    print(' n   m(n)   a(n)   earlier p   certified lower bound on a(p)')
    for n in range(3, LIMIT):
        if n in PRIME_SET:
            exponent = prime_lower_exponent(n)
            if exponent >= best:
                best, earlier = exponent, n
            continue
        if earlier is None or earlier >= n:
            raise ArithmeticError(('missing earlier prime', n))
        endpoint = witness(n)[-1]
        if max(0, endpoint-n-1) <= best:
            tally['endpoint'] += 1
            continue
        if len(possible_positions(n, endpoint)) - 1 <= best:
            tally['pruning'] += 1
            continue
        m, count = exact_count(n)
        prime_bound = 2**best
        if count > prime_bound:
            _, prime_bound = exact_count(earlier)
        if count > prime_bound:
            raise ArithmeticError(('comparison failed', n, count, earlier, prime_bound))
        tally['exact'] += 1
        print(f'{n:2d}   {m:3d}    {count:3d}     {earlier:3d}          {prime_bound}')
    total = sum(tally.values())
    expected = LIMIT-2 - bisect_right(PRIMES, LIMIT-1)
    if total != expected:
        raise ArithmeticError(('coverage', total, expected))
    print(f'All {total} composites from 4 through {LIMIT-1} verified.')
    print(f'Endpoint bounds: {tally["endpoint"]}. Pruning: {tally["pruning"]}. Exact: {tally["exact"]}.')
    print('a(0) = a(1) = a(2) = 1. Direct subset enumeration matched through n = 10.')


if __name__ == '__main__':
    main()
