"""Replay the four sharp cutoffs by bounded sieving and the depth-20 witnesses by trial division."""
from math import isqrt, prod

PRIME_POWERS = (2, 3, 4, 5, 7, 8, 9, 11, 13, 16, 17, 19, 23, 25, 27, 29, 31, 32, 37, 41)
CUTOFFS = {138: (11, 8142), 140: (10, 12634), 148: (11, 4726), 216: (9, 5882)}
WITNESSES = {4:12, 6:2, 8:0, 12:1046, 16:1566, 18:9048, 20:1910, 22:3302, 24:4946,
             28:9740, 30:12102, 32:6396, 36:4916, 40:9440, 42:6968, 48:12110, 52:32672,
             54:7478, 60:20030, 64:17516, 72:10148, 80:21170, 88:34442, 92:34610,
             96:45468, 100:32042}


def prime(n):
    return n >= 2 and all(n % k for k in range(2, isqrt(n) + 1))


def cap(t):
    possible = [p for p in range(2, t + 2) if t % (p - 1) == 0 and prime(p)]
    return t * prod(possible) // prod(p - 1 for p in possible)


def phi(n):
    value = n
    rest = n
    for p in range(2, isqrt(n) + 1):
        if rest % p == 0:
            value -= value // p
            while rest % p == 0:
                rest //= p
    if rest > 1:
        value -= value // rest
    return value


def prefix(k, z):
    for q in reversed(PRIME_POWERS[:k]):
        z = phi(q + z)
    return z


def main():
    # Euler's sieve supplies an independent table of every possible totient in the four traces.
    table = list(range(41001))
    for p in range(2, len(table)):
        if table[p] == p:
            for j in range(p, len(table), p):
                table[j] -= table[j] // p
    for output, (depth, witness) in CUTOFFS.items():
        states = {output}
        for i, q in enumerate(PRIME_POWERS[:depth], 1):
            upper = max(map(cap, states))
            assert upper < len(table)
            states = {m - q for m in range(q, upper + 1, 2) if table[m] in states}
            assert bool(states) == (i < depth)
            if i == depth - 1:
                assert witness in states
        assert prefix(depth - 1, witness) == output
        print(f'{output}: last witness {witness} at depth {depth - 1}, empty at depth {depth}')
    for output, witness in WITNESSES.items():
        assert witness % 2 == 0 and prefix(20, witness) == output
    assert len(WITNESSES) == 26
    print('Verified all 26 depth-20 witnesses.')


if __name__ == '__main__':
    main()
