"""Direct binary pencil ranks for every ordered 3×3 pair and degrees 0,1,2,3."""
from collections import Counter


def product(a, b):
    c = 0
    for i in range(3):
        for k in range(3):
            if a & (1 << (3*i+k)):
                c ^= ((b >> (3*k)) & 7) << (3*i)
    return c


def commutator(a, b):
    return product(a, b) ^ product(b, a)


def representatives():
    # First coefficient alone is conjugated. Elementary transvections generate GL(3,2).
    identity = 1 | (1 << 4) | (1 << 8)
    elementary = [identity ^ (1 << (3*i+j)) for i in range(3) for j in range(3) if i != j]
    seen = set()
    for a in range(512):
        if a in seen:
            continue
        seen.add(a)
        orbit = [a]
        for x in orbit:
            for g in elementary:
                y = product(product(g, x), g)
                if y not in seen:
                    orbit.append(y)
                    seen.add(y)
        yield a, len(orbit)


def kernel_dimension(a_columns, b_columns, degree):
    pivots = {}
    for k in range(degree + 1):
        for a, b in zip(a_columns, b_columns):
            column = (a ^ (b << 9)) << (9*k)
            while column:
                pivot = column.bit_length()
                if pivot not in pivots:
                    pivots[pivot] = column
                    break
                column ^= pivots[pivot]
    return 9*(degree+1)-len(pivots)


def expected(base_dimension, degree):
    if base_dimension == 18:
        return 9*(degree+1)
    if base_dimension == 10:
        return 5*(degree+1)
    if base_dimension == 8:
        return 5*degree+3
    if base_dimension == 6:
        return 3*(degree+1)
    delta = base_dimension-3
    return 2*degree+1+max(0, degree-1+delta)


def main():
    brackets = [[commutator(a,1 << j) for j in range(9)] for a in range(512)]
    tallies = [Counter() for _ in range(4)]
    for a, multiplicity in representatives():
        for b in range(512):
            dimensions = [kernel_dimension(brackets[a],brackets[b],r) for r in range(4)]
            for r, actual in enumerate(dimensions):
                assert expected(dimensions[1],r) == actual, (a,b,r,actual)
                tallies[r][actual] += multiplicity
    for r, counts in enumerate(tallies):
        assert sum(counts.values()) == 512**2
        print(f'r={r} pairs={sum(counts.values())} companions={sum(n*2**e for e,n in counts.items())} dimensions={dict(sorted(counts.items()))}')


if __name__ == '__main__':
    main()
