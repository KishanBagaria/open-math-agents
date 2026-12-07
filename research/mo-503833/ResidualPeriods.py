"""Classify nontrivial residual Cayley labels by two finite-field polynomial gcds."""
from math import gcd
from argparse import ArgumentParser

# Two bitsets record the coefficients 1 and 2 in F_3[X].
def add(a,b):
    x,y=a
    z,t=b
    return (x & ~(z|t)) | (z & ~(x|y)) | (y&t), (y & ~(z|t)) | (t & ~(x|y)) | (x&z)

def degree(a):
    return max(a[0].bit_length(),a[1].bit_length())-1

def rem(a,b):
    n=degree(b)
    top=b[0].bit_length()==n+1
    while (m:=degree(a))>=n:
        same=(a[0].bit_length()==m+1)==top
        x,y=b[::-1] if same else b
        a=add(a,(x<<(m-n),y<<(m-n)))
    return a

def pgcd(a,b):
    while b!=(0,0):
        a,b=b,rem(a,b)
    return a

def classify(p,W=None):
    if W is None:
        W=(2**p+1)//3
    assert W>1 and W%3 and pow(-2,p,W)==1 and p>3
    H={pow(-2,j,W) for j in range(p)}
    assert len(H)==p
    a=sum(1<<i for i in H)
    b=sum(1<<(W-i) for i in H)
    assert not a&b
    q=((1<<W)-1,0)
    s=(b,a)
    e=add((a|b,0),(1,0) if p%3==1 else (0,1))
    gs=pgcd(q,s)
    ge=pgcd(q,e)
    both=degree(pgcd(gs,ge))
    return W,W-1-degree(gs)-degree(ge)+both,degree(ge)-both,degree(gs)-both,both


if __name__ == '__main__':
    parser=ArgumentParser(description=__doc__)
    parser.add_argument('--case', nargs=2, type=int, action='append',
                        metavar=('PERIOD','LABEL_ORDER'))
    tests=parser.parse_args().case or [(83,499),(107,643),(367,2203)]
    print('period order nonzero_both only_B_zero only_S_zero both_zero')
    for p,d in tests:
        print(p,*classify(p,d))
