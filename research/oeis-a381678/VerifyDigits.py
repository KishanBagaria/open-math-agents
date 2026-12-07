"""Replay the decimal suffix orbit, its histogram, and the neighboring-power automaton."""
from collections import Counter
from math import comb
from fractions import Fraction

def coefficient(d, j):
    if 0 <= j <= d:
        return comb(d, j) * 9**(d-j)
    return 0

def matrix():
    m = [[0]*11 for _ in range(11)]
    for s in range(11):
        for a in range(10):
            if a != 1 and (a+s) % 10 != 1:
                m[s][a+(a+s)//10] += 1
    return m

def matvec(m, v):
    return [sum(a*b for a,b in zip(row, v)) for row in m]

def main():
    for d in range(5):
        modulus, period = 1000*10**d, 50*10**d
        mask = bytearray(modulus)
        hist = Counter()
        adjacent = Counter()
        r = 1
        for _ in range(period):
            assert r % 40 in (1, 11) and mask[r] == 0
            mask[r] = 1
            a = str(r).count("1")
            r = 11*r % modulus
            b = str(r).count("1")
            hist[a] += 1
            adjacent[a,b] += 1
        assert r == 1 and sum(mask) == 2*(modulus//40)
        assert dict(hist) == {j:41*coefficient(d,j-1)+9*coefficient(d,j-2)
                              for j in range(1,d+3)}
        paired = [1]*11
        m = matrix()
        for _ in range(d):
            paired = matvec(m, paired)
        predicted = 0
        for last3 in range(1000):
            if last3 % 40 not in (1,11):
                continue
            if str(last3).count("1") != 1 or str(11*last3 % 1000).count("1") != 1:
                continue
            predicted += paired[(11*last3)//1000]
        assert adjacent[1,1] == predicted
        print(f"d={d}  period={period:,}  marginal={dict(sorted(hist.items()))}  pair(1,1)={predicted:,}")
    m = matrix()
    v = [1]*11
    for _ in range(9):
        v = matvec(m, v)
    assert v == [183272549,163095098,163095099,165282541,165282605,165316082,
                 165320226,165320736,165591360,165591367,183272549]
    ratios = [Fraction(a,b) for a,b in zip(matvec(m,v),v)]
    assert Fraction(82067530,10000000) <= min(ratios)
    assert max(ratios) <= Fraction(82067533,10000000)
    third = [[matvec(m, matvec(m, col))[i] for col in zip(*m)] for i in range(11)]
    assert min(min(row) for row in third) == 6
    print("Exact spectral row-ratio bounds:", min(ratios), max(ratios))
    print("Smallest entry of M^3:", min(min(row) for row in third))

if __name__ == "__main__":
    main()
