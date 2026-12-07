"""Check a sufficient monotonicity condition using cube classes and common positions."""
from collections import Counter
from math import isqrt
import sys

def least_factors(n):
    spf=list(range(n+1))
    for p in range(2,isqrt(n)+1):
        if spf[p]!=p:continue
        for y in range(p*p,n+1,p):
            if spf[y]==y:spf[y]=p
    return spf

def cube_key(y,spf):
    a,b=1,1
    while y>1:
        t=spf[y];v=0
        while y%t==0:
            v+=1;y//=t
        if v%3==1:a*=t
        elif v%3==2:b*=t
    return a,b

def first(p,keys):
    x=p+1
    shared=[i for i in range(p+3,3*p) if i not in (2*p,2*(p+2))]
    present=Counter(keys[y] for y in shared)
    for e in (3*p+1,3*p+2,3*p+4,3*p+5):
        k=keys[e]
        if k==(1,1) or present[k]+present[k[::-1]]>=2:
            return e,[y for y in shared if keys[y] in (k,k[::-1])][:2]

if __name__=='__main__':
    n=int(sys.argv[1])
    spf=least_factors(3*n+6)
    keys=[(1,1)]+[cube_key(i,spf) for i in range(1,len(spf))]
    from bisect import bisect_left
    from collections import defaultdict
    index=defaultdict(list)
    for i,k in enumerate(keys):
        index[min(k,k[::-1])].append(i)
    twins=success=0
    failures=[]
    for p in range(3000,n+1):
        if spf[p]!=p or spf[p+2]!=p+2:continue
        twins+=1
        if p//220 - p//240 < 2:continue
        def two_witnesses(k):
            vals=index[min(k,k[::-1])]
            a=bisect_left(vals,p+3); b=bisect_left(vals,3*p)
            return [y for y in vals[a:min(b,a+4)] if y not in (2*p,2*(p+2))][:2]
        for e in (3*p+1,3*p+2,3*p+4,3*p+5):
            k=keys[e]
            witnesses=two_witnesses(k)
            if k==(1,1):length=0
            elif len(witnesses)==2:length=1
            else:
                length=0
                valid=True
                for a in k:
                    while a>1:
                        prime=spf[a]
                        if len(two_witnesses((prime,1)))<2:
                            valid=False; break
                        a//=prime; length+=1
                    if not valid:break
                if not valid:continue
            m=p//220-p//240
            # If max(F)-min(F) <= rho*mass, max(F)/min(F) <=
            # (1+2*rho)/(1-2*rho), rho=(2/11)^m.
            if (2**length)*4*(2**m) >= 11**m-2*2**m:continue
            success+=1
            if success<10:print(p,p+2,e,length,witnesses)
            break
        else:
            failures.append(p)
    print('Uncertified starts with >=2 blocks:',len(failures),failures[:70])
    print(f'{success} certified comparisons among {twins} twin pairs from 3000 through {n}')
