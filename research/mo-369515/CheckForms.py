"""Independent checks on Boolean inclusion matrices, using integer elimination."""
from math import gcd


def inertia(matrix):
    # Symmetric eliminations followed by a positive common rescaling.
    a = [row[:] for row in matrix]
    pos = neg = 0
    while a:
        n = len(a)
        pivot = next((i for i in range(n) if a[i][i]), None)
        if pivot is None:
            pair = next(((i, j) for i in range(n) for j in range(i) if a[i][j]), None)
            if pair is None:
                return pos, neg, n
            # A nonzero symmetric pair with zero diagonals contributes both signs.
            # Replacing basis vector i by i+j creates a diagonal pivot.
            i, j = pair
            a[i] = [u + v for u, v in zip(a[i], a[j])]
            for row in a:
                row[i] += row[j]
            pivot = i
        a[0], a[pivot] = a[pivot], a[0]
        for row in a:
            row[0], row[pivot] = row[pivot], row[0]
        v = a[0][0]
        pos += v > 0
        neg += v < 0
        sign = 1 if v > 0 else -1
        b = [[sign * (v * a[i][j] - a[i][0] * a[0][j]) for j in range(1, n)]
             for i in range(1, n)]
        common = gcd(*(gcd(*row) for row in b))
        a = [[x // max(1, common) for x in row] for row in b]
    return pos, neg, 0


def nullity(matrix, p):
    a = [[x % p for x in row] for row in matrix]
    rank = 0
    for j in range(len(a)):
        pivot = next((i for i in range(rank, len(a)) if a[i][j]), None)
        if pivot is None:
            continue
        a[rank], a[pivot] = a[pivot], a[rank]
        u = pow(a[rank][j], -1, p)
        for i in range(rank + 1, len(a)):
            v = u * a[i][j] % p
            if v:
                a[i] = [(x - v * y) % p for x, y in zip(a[i], a[rank])]
        rank += 1
    return len(a) - rank


for n in range(8):
    size = 2**n
    z = [[int(i & j == i) for j in range(size)] for i in range(size)]
    m = [[z[i][j] + z[j][i] for j in range(size)] for i in range(size)]
    if n % 2:
        zeros = (size - 2) // 3
        delta = 3 ** ((n - 1) // 2)
        expected = ((size + 1) // 3 + delta, (size + 1) // 3 - delta, zeros)
    elif n:
        delta = 2 * 3 ** (n // 2 - 1)
        expected = (size // 2 + delta, size // 2 - delta, 0)
    else:
        expected = (1, 0, 0)
    assert inertia(m) == expected
    for a, b in [(1, 1), (1, -1), (2, 3), (6, -6), (0, -4)]:
        pencil = [[a*z[i][j] + b*z[j][i] for j in range(size)] for i in range(size)]
        g = gcd(a, b)
        c = -b if n % 2 else b
        regular = [g, g, abs(a**3 + c**3) // g**2]
        if n % 2:
            diag = [g, (a*a + a*b + b*b) // g] + regular * ((size - 2) // 3)
        else:
            diag = [abs(a+b)] + regular * ((size - 1) // 3)
        for p in (2, 3, 5, 7, 19):
            assert nullity(pencil, p) == sum(v % p == 0 for v in diag)
    print(f'n={n} inertia={expected}, 25 modular pencil tests passed')
