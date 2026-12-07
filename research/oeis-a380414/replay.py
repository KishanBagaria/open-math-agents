from math import isqrt
from pathlib import Path


def totient(n):
    rest, value = n, n
    for p in range(2, isqrt(n) + 1):
        if rest % p == 0:
            value -= value // p
            while rest % p == 0:
                rest //= p
    if rest > 1:
        value -= value // rest
    return value


q = (2, 3, 4, 5, 7, 8, 9, 11, 13, 16, 17, 19, 23, 25, 27, 29, 31, 32, 37, 41)
good = {1, 2, 4, 6, 8}
for tail in range(0, 1047, 2):
    value = tail
    for term in reversed(q):
        value = totient(term + value)
    if tail < 1046:
        assert value in good, (tail, value)
    else:
        assert value not in good
        print(f"First failing even continuation at depth 20: tail={tail}, output={value}")
