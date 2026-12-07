"""Exhaustively test the two open A351876 obligations for normalized roots through 10^D."""
from functools import lru_cache
from collections import Counter
import sys

sys.set_int_max_str_digits(0)

def roots(bound):
    for base in (2,5):
        a=1 if base==2 else 5
        while a<=bound:
            ab=a
            while ab<=bound:
                abc=ab
                while abc<=bound:
                    yield abc
                    abc*=7
                ab*=3
            a*=base

def step(q):
    digits=str(q*q*q)
    c2=digits.count('2')+2*digits.count('4')+digits.count('6')+3*digits.count('8')
    c5=digits.count('5')
    c3=digits.count('3')+digits.count('6')+2*digits.count('9')
    c7=digits.count('7')
    z=min(c2,c5)
    r=(2**(c2-z))*(5**(c5-z))*(3**c3)*(7**c7)
    return r,z


@lru_cache(maxsize=None)
def depth(q,limit):
    if q==1:return 0
    if limit==0:return None
    r,z=step(q)
    if r==1:
        t=1+int(z>0)
        return t if t<=limit else None
    t=depth(r,limit-1)
    return t+1 if t is not None else None

def main(D):
    C=Counter()
    difficult=[]
    for q in roots(10**D):
        t=depth(q,10)
        C[t]+=1
        if t is not None and t>=9:difficult.append((q,t))
    print('maximum root',10**D,'normalized roots',sum(C.values()),'counts',sorted((str(k),v) for k,v in C.items()),'depth at least 9',difficult)
if __name__=='__main__':main(int(sys.argv[1]))
