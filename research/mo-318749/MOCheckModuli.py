"""Independent finite checks for the periodic-invariant-set obstruction.

Run with python3 check_moduli.py. All arithmetic is exact.
"""
from collections import deque
from math import gcd, isqrt


def prime(n):
    return n >= 2 and all(n % t for t in range(2, isqrt(n) + 1))


def check_field_products(bound):
    primes = [q for q in range(5, bound + 1) if prime(q)]
    count, max_distance = 0, 0
    for q in primes:
        inv2 = pow(2, -1, q)
        generators = [(t * inv2 % q, t - 1) for t in range(2, q)]
        queue = deque([(1, 1, 0)])
        seen = {(1, 1)}
        while queue:
            x, y, d = queue.popleft()
            for a, b in generators:
                state = (x * a % q, y * b % q)
                if state not in seen:
                    seen.add(state)
                    queue.append((*state, d + 1))
                    max_distance = max(max_distance, d + 1)
        assert len(seen) == (q - 1) ** 2, q
        # The independent direct calculation of the inverse-pair fiber.
        fiber = {(2 - t - pow(t, -1, q)) % q for t in range(2, q)}
        assert len(fiber) == (q - 1) // 2
        assert {pow(x, (q - 1) // 2, q) for x in fiber} == {1, q-1}
        count += len(seen)
    print(f"normalized two-product generators: {len(primes)} fields to {bound}, "
          f"{count} product pairs reached, maximum word length {max_distance}")


def check_dyadic(max_k):
    class_count, max_distance = 0, 0
    for k in range(1, max_k + 1):
        m = 1 << k
        rev = [[] for _ in range(m)]
        for r in range(2, m, 2):
            power = r & -r
            a = power.bit_length() - 1
            c = 3 * (power // 2) - 1
            # Enumerate every odd lift w with 2^a*w equal to r modulo 2^k.
            for w in range(r // power, m, m // power):
                assert w % 2 and (power * w) % m == r
                rev[c * (w + 1) % m].append(r)
        # No odd residue may be needed as an intermediate.
        dist = {0: 0}
        queue = deque([0])
        while queue:
            v = queue.popleft()
            for u in rev[v]:
                if u not in dist:
                    dist[u] = dist[v] + 1
                    queue.append(u)
        assert len(dist) == m // 2, k
        class_count += len(dist)
        max_distance = max(max_distance, max(dist.values()))
    print(f"2-adic semiprime edges: {class_count} even classes through 2^{max_k} "
          f"reached zero, greatest distance {max_distance}")


def direct(n):
    sigma = sum(t for t in range(1, n + 1) if n % t == 0)
    phi = sum(gcd(n, t) == 1 for t in range(1, n + 1))
    return sigma + phi - n


def sieve_steps(limit):
    phi = list(range(limit + 1))
    sigma = [0] * (limit + 1)
    for d in range(1, limit + 1):
        for n in range(d, limit + 1, d):
            sigma[n] += d
        if d >= 2 and phi[d] == d:
            for n in range(d, limit + 1, d):
                phi[n] -= phi[n] // d
    return [p + s - n for n, (p, s) in enumerate(zip(phi, sigma))]


def check_actual_moduli(bound, sample_factor):
    steps = sieve_steps(bound * sample_factor)
    assert all(steps[n] == direct(n) for n in range(1, 501))
    checked, max_distance = 0, 0
    for m in range(1, bound + 1):
        rev = [set() for _ in range(m)]
        for n in range(1, sample_factor * m + 1):
            rev[steps[n] % m].add(n % m)
        dist = {1 % m: 0}
        queue = deque(dist)
        while queue:
            v = queue.popleft()
            for u in rev[v]:
                if u not in dist:
                    dist[u] = dist[v] + 1
                    queue.append(u)
        assert len(dist) == m, (m, sorted(set(range(m)) - dist.keys()))
        checked += m
        max_distance = max(max_distance, max(dist.values()))
    print(f"actual-integer residue graph: {checked} classes through modulus {bound}, "
          f"all reached the class of one, greatest distance {max_distance} "
          f"(representatives at most {sample_factor} times the modulus)")


if __name__ == "__main__":
    check_field_products(101)
    check_dyadic(14)
    check_actual_moduli(256, 320)
