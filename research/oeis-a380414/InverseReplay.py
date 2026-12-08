"""Check the six inverse images using the definition of Euler's totient."""
from functools import cache
from math import gcd, prod

prefix = (2, 3, 4, 5, 7, 8)
primes = [p for p in range(2, 76) if all(p % k for k in range(2, p))]
assert 74 * prod(primes) < 601 * prod(p - 1 for p in primes)


@cache
def phi(n):
    return sum(gcd(n, i) == 1 for i in range(n))


expected = [{2, 10}, {2, 4, 20}, {0, 2, 22, 30}, {0, 2, 42, 58},
            {38, 44, 54}, {62, 74}, set()]
for k, p in enumerate(prefix):
    assert max(expected[k]) <= 74
    reachable = {x for x in range(0, 601 - p, 2) if phi(p + x) in expected[k]}
    assert reachable == expected[k + 1], (k, reachable)
    print(k + 1, sorted(reachable))

values = []
for n in range(6):
    y = 0
    for p in reversed(prefix[:n]):
        y = phi(p + y)
    values.append(y)
assert values == [0, 1, 2, 2, 4, 4], values
print('Initial values (including index zero in Lean):', values)
