"""Check table counts, all shared states, and optionally the OEIS reference file."""
import argparse
import csv
from collections import Counter
from functools import cache
from math import isqrt
from pathlib import Path


@cache
def phi(n):
    value = rest = n
    for p in range(2, isqrt(n) + 1):
        if rest % p == 0:
            value -= value // p
            while rest % p == 0:
                rest //= p
    return value - value // rest if rest > 1 else value


def powers(limit):
    values = []
    for p in range(2, limit + 1):
        if any(p % i == 0 for i in range(2, isqrt(p) + 1)):
            continue
        v = p
        while v <= limit:
            values.append(v)
            v *= p
    return sorted(values)


def descend(q, hi, lo, value):
    for i in range(hi - 1, lo - 1, -1):
        value = phi(q[i] + value)
    return value


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument('terms', type=Path)
    ap.add_argument('blocks', type=Path)
    ap.add_argument('--oeis', type=Path)
    args = ap.parse_args()
    terms = list(map(int, args.terms.read_text().split()))
    assert len(terms) == 100000
    assert Counter(terms) == {1: 1, 2: 2, 4: 99621, 6: 81, 8: 295}
    assert terms[1108] == 8 and all(v == 4 for v in terms[1109:])
    if args.oeis:
        reference = [tuple(map(int, s.split())) for s in args.oeis.read_text().splitlines()
                     if s.strip() and not s.lstrip().startswith('#')]
        assert reference == list(enumerate(terms[:10000], 1))
    q = powers(10000)
    checkpoints = Counter()
    previous = 1110
    with args.blocks.open() as inp:
        for row in csv.DictReader(inp):
            left, right, depth, value = (int(row[k]) for k in ('first','last','common_depth','common_tail'))
            assert left == previous and left < right <= left + 128 and 15 <= depth <= left
            previous = right
            checkpoints[depth, value] += 1
    assert previous == 100000
    assert checkpoints == {(15,108):3, (86,2400):53, (347,8640):716, (786,39072):1}
    for depth, value in checkpoints:
        assert descend(q, depth, 15, value) == 108
    assert descend(q, 15, 0, 108) == 4
    for n, at16, at15, output in [(1109,198,226,8), (1110,104,108,4), (1141,80,108,4)]:
        assert descend(q,n,16,0) == at16
        assert descend(q,16,15,at16) == at15
        assert descend(q,15,0,at15) == output
    print('100000 values, 773 overlapping blocks, four shared states and three boundary witnesses verified.')


if __name__ == '__main__':
    main()
