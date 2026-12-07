"""Conditional class fractions in each abelianization fiber of a cyclic wreath product."""
from fractions import Fraction
from math import comb, factorial
from itertools import product

def clean_fraction(r, s, sign, color):
    assert r>=2 and s>=1 and sign in (0,1) and 0<=color<s
    good=0
    for j in range(r+1):
        rem=r-j
        perm=factorial(rem)//2 if rem>=2 else int(sign==0)
        decorations=s**(rem-1) if rem else int(color==0)
        good+=(-1)**j*comb(r,j)*perm*decorations
    return Fraction(good,factorial(r)*s**(r-1)//2)

if __name__=='__main__':
    choices=[]
    for r,s in [(5,1),(10,2),(40,3)]:
        cases=[(clean_fraction(r,s,sign,color),sign,color)
               for sign,color in product(range(2),range(s))]
        print((r,s),'minimum and maximum',min(cases),max(cases))
        choices.append([min(cases)[0],max(cases)[0]])
    low,high=[choices[0][k]*choices[1][k]*choices[2][k] for k in (0,1)]
    print('conditional lower',low,float(low))
    print('conditional upper',high,float(high))
