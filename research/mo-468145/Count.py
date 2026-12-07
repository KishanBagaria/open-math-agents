"""Exact counts for the fibers of the 3 by 3 Manin pencil. Uses only the standard library."""
from fractions import Fraction
from math import factorial
def strata(q):
    L = q*q+q+1
    L2 = q**4+q*q+1
    H = L*L
    nilpoints = L*(q+1)
    mult = q*q*(q*q-1)*(q*q-q)
    T = q**12+q*(q-1)*H*(q**5-q**3)+q*(q**9-q**3)
    commuting = {18:q*q, 10:q*q*(q*q-1)*H, 8:2*q*q*L*(q*q-1)*(q*q-q)}
    commuting[6] = T-sum(commuting.values())
    contained = 2*L*(L-1)
    I = H*(sum(q**i for i in range(7))-L)-(q+1)*contained
    split = (H*(H-1-(q+1)**2)+nilpoints-contained*(q+1)*q)//2
    tangent = H*sum(q**i for i in range(4))-nilpoints*L-contained*(q+1)
    inert = (L2**2-L2*(q*q+1)-(H-nilpoints)-contained*(q*q-q))//2
    one = I-2*split-tangent
    two = split+tangent+inert
    noncommuting={8:mult*contained,5:mult*two,4:mult*one}
    noncommuting[3]=q**18-T-sum(noncommuting.values())
    return {d:commuting.get(d,0)+noncommuting.get(d,0) for d in [3,4,5,6,8,10,18]}
def count(q):
    return sum(n*q**d for d,n in strata(q).items())
def coefficients():
    # Newton interpolation. The displayed polynomial counts have degree at most 21.
    diffs=[count(x) for x in range(26)]
    coeff=[Fraction(0)]*len(diffs)
    basis=[Fraction(1)]
    for i in range(len(coeff)):
        for k,val in enumerate(basis): coeff[k]+=val*Fraction(diffs[0],factorial(i))
        basis=[a-i*b for a,b in zip([0]+basis,basis+[0])]
        diffs=[b-a for a,b in zip(diffs,diffs[1:])]
    return [int(v) if v.denominator==1 else v for v in coeff]
if __name__=='__main__':
    for q in [2,3,4,5]:print(q,strata(q),count(q))
    print('coefficients from constant term up:',coefficients())
