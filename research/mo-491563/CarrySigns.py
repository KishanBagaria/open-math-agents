"""Independent exact recurrence checks of the four signed ternary count formulas."""
from collections import Counter
from fractions import Fraction

def expected(d):
    return (
        2**(d-2),
        (d+1)*2**(d-2),
        (d-2)*(d+1)*Fraction(2)**(d-5),
        5*(d-1)*Fraction(2)**(d-4),
    )

a=b=1
counts=Counter([1,1])
for n in range(2,3**8):
    a,b=b,((2*n-1)*b+3*(n-1)*a)//n
    counts[b%27]+=1
    for d in range(3,9):
        if n+1!=3**d:
            continue
        actual=tuple(sum(c for r,c in counts.items() if r%q==s)
                     for q,s in [(9,3),(9,6),(27,9),(27,18)])
        assert actual==expected(d)
        print(f'd={d}: {actual}')
