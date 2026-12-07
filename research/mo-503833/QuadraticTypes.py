"""Counts of residual degree-p disks by cubic-return test and quadratic square class."""
from ResidualPeriods import add, degree, pgcd

def orbit_counts(p, d):
    h = {pow(-2, j, d) for j in range(p)}
    assert len(h) == p and -3 % d in h and d == 6*p + 1
    positive = sum(1 << i for i in h)
    negative = sum(1 << (d-i) for i in h)
    q = ((1 << d)-1, 0)
    s = (negative, positive)
    # B/W = 1 + sum(x^h+x^-h)/p in characteristic three.
    periods = (positive | negative, 0)
    if p % 3 == 2:
        periods = periods[::-1]
    quotient = add((1, 0), periods)
    result = []
    for scalar in [0, 1, 2]:
        test = add(quotient, [(0,0), (0,1), (1,0)][scalar])
        divisor = pgcd(q, test)
        total = degree(divisor)
        split = degree(pgcd(divisor, s))
        assert total % p == split % p == 0
        result.append((split // p, (total-split) // p))
    return result

if __name__ == '__main__':
    for p,d in [(83,499),(107,643),(367,2203)]:
        print(p, d, orbit_counts(p,d))
