"""Check the arithmetic obstruction independently on fixed reproducible samples."""
from math import gcd, prod
from random import Random


def digits(x):
    return len(str(x))


def step(x):
    d = digits(x)
    return x // d if x % d == 0 else d * x


def inspect(seed, limit):
    d0 = digits(seed)
    h = digits(d0) + 1
    width = limit * h
    assert d0 >= 10 and d0 + width <= 10**h
    u, actual, multiplier = seed, seed, 1
    trace = []
    running = True
    successes = 0
    for i in range(limit):
        d = digits(u)
        assert d0 + i <= d <= d0 + i * h
        reflection = prod(d - a for a in trace)
        assert 1 <= reflection <= width**i
        assert gcd(d, multiplier) == gcd(d, reflection)
        assert (u % d == 0) == (seed * reflection % d == 0)
        if running:
            assert actual == u
            if actual % d:
                successes += 1
            else:
                running = False
            actual = step(actual)
        trace.append(d)
        multiplier *= d
        u *= d
        assert u == seed * multiplier
    return successes


if __name__ == '__main__':
    rng = Random(412623)
    for d in (10, 26, 100, 256, 1000):
        n = 256
        runs = [inspect(rng.randrange(10**(d-1), 10**d), 12) for _ in range(n)]
        print(f"{d} digits: {n} checked; all 12 initial multiplications for {runs.count(12)}")
