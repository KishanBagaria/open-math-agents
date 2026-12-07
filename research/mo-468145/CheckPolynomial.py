"""Expand every incidence expression over Q[q], independently of interpolation."""
import json
from fractions import Fraction
from pathlib import Path
from Count import strata

class Poly:
    def __init__(self, coefficients):
        if isinstance(coefficients, (int, Fraction)):
            coefficients = [coefficients]
        self.c = list(map(Fraction, coefficients))
        while self.c and not self.c[-1]:
            self.c.pop()

    def __add__(self, other):
        if not isinstance(other, Poly):
            other = Poly(other)
        n = max(len(self.c), len(other.c))
        return Poly([a+b for a,b in zip(self.c+[0]*(n-len(self.c)), other.c+[0]*(n-len(other.c)))])

    __radd__ = __add__

    def __neg__(self):
        return Poly([-a for a in self.c])

    def __sub__(self, other):
        return self + (-other)

    def __rsub__(self, other):
        return -self + other

    def __mul__(self, other):
        if not isinstance(other, Poly):
            other = Poly(other)
        out = [Fraction(0)] * (len(self.c)+len(other.c))
        for i,a in enumerate(self.c):
            for j,b in enumerate(other.c):
                out[i+j] += a*b
        return Poly(out)

    __rmul__ = __mul__

    def __pow__(self, n):
        out = Poly(1)
        for _ in range(n):
            out *= self
        return out

    def __floordiv__(self, denominator):
        assert denominator == 2
        return Poly([a / denominator for a in self.c])

q = Poly([0,1])
stratum = strata(q)
table = json.loads(Path(__file__).with_name("strata.json").read_text())
for d, polynomial in stratum.items():
    assert polynomial.c == table[str(d)]
total = sum(q**d * polynomial for d, polynomial in stratum.items())
expected = [0]*9 + [-1,-1,3,5,3,-6,-9,-4,1,5,2,2,1]
assert total.c == expected
assert sum(stratum.values()).c == (q**18).c
print("Seven strata sum to q^18 ordered pairs.")
print("Weighted sum coefficients in ascending order:", expected)
