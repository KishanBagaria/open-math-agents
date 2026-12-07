"""Independently compute the degree-30 fixed polynomial and its 3-discriminant."""
from itertools import zip_longest

def subtract(a, b):
    c = [x - y for x, y in zip_longest(a, b, fillvalue=0)]
    while c and not c[-1]:
        c.pop()
    return c

def multiply(a, b):
    c = [0] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            c[i+j] += x*y
    return c

def determinant(matrix):
    """Bareiss fraction-free elimination for the integer Sylvester matrix."""
    a = [row[:] for row in matrix]
    sign = previous = 1
    for j in range(len(a) - 1):
        k = next((i for i in range(j, len(a)) if a[i][j]), None)
        if k is None:
            return 0
        if k != j:
            a[j], a[k] = a[k], a[j]
            sign = -sign
        pivot = a[j][j]
        for i in range(j + 1, len(a)):
            for t in range(j + 1, len(a)):
                numerator = pivot*a[i][t] - a[i][j]*a[j][t]
                a[i][t], remainder = divmod(numerator, previous)
                assert remainder == 0
            a[i][j] = 0
        previous = pivot
    return sign * a[-1][-1]

def period_five():
    n, d = [0, 1], [1]
    for _ in range(5):
        n, d = subtract(multiply(n,n), multiply(d,d)), multiply(n,d)
    return subtract(n, [0] + d)

if __name__ == '__main__':
    g = period_five()
    degree = len(g)-1
    derivative = [j*g[j] for j in range(1,len(g))]
    matrix = []
    for poly, count in ((g,degree-1),(derivative,degree)):
        for j in range(count):
            matrix.append([0]*j + list(reversed(poly)) + [0]*(count-1-j))
    numerator = (-1)**(degree*(degree-1)//2) * determinant(matrix)
    disc, rem = divmod(numerator,g[-1])
    assert rem == 0 and disc != 0
    value, v = abs(disc), 0
    while value % 3 == 0:
        value //= 3
        v += 1
    assert degree == v == 30
    print('degree',degree,'leading coefficient',g[-1],'v3(discriminant)',v)
