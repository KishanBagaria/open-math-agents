"""Compare the fixed-base formula with Karttunen's published A166040 table."""
from math import isqrt
from pathlib import Path
import sys


def jacobi(u, m):
    sign = 1
    u %= m
    while u:
        while u % 2 == 0:
            u //= 2
            if m % 8 in (3, 5):
                sign = -sign
        if u % 4 == m % 4 == 3:
            sign = -sign
        u, m = m % u, u
    return sign if m == 1 else 0


def coefficients(d, t):
    s = [0]
    for i in range(1, d):
        s.append(s[-1] + jacobi(i, d))
    c = jacobi(t, d)
    bulk = sum(u == c*v for u in s for v in s)
    tail = sum(s[(t*j+i) % d] == c*s[j] for j in range(d) for i in range(t))
    return bulk, tail


def check(table):
    data = dict(tuple(map(int, line.split())) for line in Path(table).read_text().splitlines()
                if line.strip() and line.strip()[0].isdigit())
    count = 0
    for d in range(3, 101, 2):
        if isqrt(d)**2 == d:
            continue
        for p in range(3, 100, 2):
            if any(p % q == 0 for q in range(2, isqrt(p)+1)):
                continue
            n = (d*p*p - 1)//2
            if n not in data:
                continue
            k, t = divmod(p, d)
            a, b = coefficients(d, t)
            assert data[n] + 1 == p*(k*a+b), (d,p,n)
            count += 1
    print(f'All {count} in-range pairs passed for nonsquare odd D ≤ 100 and odd prime p < 100.')


if __name__ == '__main__':
    check(sys.argv[1])
