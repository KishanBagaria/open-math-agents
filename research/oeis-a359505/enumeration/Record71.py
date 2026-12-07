"""Verify m(p)=71 at an explicit 31-digit prime using integer arithmetic.

For every prime proposed below, a Pratt certificate gives an element of
multiplicative order n-1. Its n-1 distinct powers form a subgroup of the
units of Z/nZ, forcing all n-1 nonzero residues to be units, so n is prime.
"""
from math import gcd, lcm, prod

PRATT = {
    3: (2, (2,)),
    5: (2, (2, 2)),
    7: (3, (2, 3)),
    11: (2, (2, 5)),
    13: (2, (2, 2, 3)),
    17: (3, (2, 2, 2, 2)),
    19: (2, (2, 3, 3)),
    29: (2, (2, 2, 7)),
    31: (3, (2, 3, 5)),
    71: (7, (2, 5, 7)),
    101: (2, (2, 2, 5, 5)),
    103: (5, (2, 3, 17)),
    151: (6, (2, 3, 5, 5)),
    163: (2, (2, 3, 3, 3, 3)),
    181: (2, (2, 2, 3, 3, 5)),
    191: (19, (2, 5, 19)),
    211: (2, (2, 3, 5, 7)),
    313: (10, (2, 2, 2, 3, 13)),
    463: (3, (2, 3, 7, 11)),
    761: (6, (2, 2, 2, 5, 19)),
    4567: (3, (2, 3, 761)),
    6841: (22, (2, 2, 2, 3, 3, 5, 19)),
    8863: (3, (2, 3, 7, 211)),
    12671: (14, (2, 5, 7, 181)),
    82207: (3, (2, 3, 3, 4567)),
    83071: (14, (2, 3, 3, 5, 13, 71)),
    328829: (2, (2, 2, 82207)),
    4363969: (41, (2, 2, 2, 2, 2, 2, 3, 7, 17, 191)),
    38266421: (2, (2, 2, 5, 151, 12671)),
    730658039: (13, (2, 11, 101, 328829)),
    8747210159: (7, (2, 17, 19, 163, 83071)),
    2274274641341: (2, (2, 2, 5, 13, 8747210159)),
    645903818160889: (11, (2, 2, 2, 3, 7, 7, 31, 463, 38266421)),
    120941376877231699: (3, (2, 3, 8863, 2274274641341)),
    2159409493556740757961991: (3, (2, 3, 3, 5, 29, 6841, 120941376877231699)),
    4119017824214232780009583814399: (73, (2, 4363969, 730658039, 645903818160889)),
}


def main():
    prime = {2}
    for n, (g, factors) in sorted(PRATT.items()):
        assert all(q in prime for q in factors)
        assert prod(factors) == n - 1 and pow(g, n - 1, n) == 1
        assert all(pow(g, (n - 1) // q, n) != 1 for q in set(factors))
        prime.add(n)

    p = 4119017824214232780009583814399
    a, b = 71, 348086013313878826479683139245
    factors_b = [5, 103, 313, 2159409493556740757961991]
    assert p in prime and a in prime
    assert prod(factors_b) == b and all(q in prime for q in factors_b)
    assert len(factors_b) == len(set(factors_b))
    assert 2 <= a <= b < p and gcd(a, b) == 1 and a * b % p == 1
    assert p + 1 == 13 * 4 * lcm(*range(1, 71))
    for x in range(2, 71):
        assert (p + 1) % (4 * x) == 0
        bad = (p + 1) // x
        assert bad == pow(x, -1, p) and bad % 4 == 0
    print(f"p={p} m(p)={a} b={b} Pratt_nodes={len(prime)}")


if __name__ == "__main__":
    main()
