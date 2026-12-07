"""Exhaustively count all affine points in three explicitly constructed fields."""
from collections import Counter
from itertools import product


def direct(r):
    # F7, F7[i] (i²=-1), F7[w] (w³=2). The nonzero cubes in F7 are ±1.
    elements = list(product(range(7), repeat=r))
    rel = [-1, -1, 2][r - 1]
    zero = (0,) * r
    one = (1,) + zero[1:]
    def mul(a, b):
        c = [0] * r
        for i, x in enumerate(a):
            for j, y in enumerate(b):
                q, k = divmod(i + j, r)
                c[k] += x * y * (rel if q else 1)
        return tuple(x % 7 for x in c)
    def sub(a,b):return tuple((x-y)%7 for x,y in zip(a,b))
    squares = Counter(mul(y, y) for y in elements)
    cubes = Counter(mul(x, mul(x,x)) for x in elements)
    fourths = Counter(mul(s,s) for t in elements for s in [mul(t,t)])
    n = sum(cx*ct*squares[sub(sub(x,t),one)] for x,cx in cubes.items() for t,ct in fourths.items())
    q = 7**r
    assert n==q*q-2*q
    print(f'q={q}: {n} affine (t,X,Y), character sum={n-q*q}, trace={(n-q*q)//q}')


if __name__ == '__main__':
    for r in (1,2,3):direct(r)
