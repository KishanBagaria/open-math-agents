"""Verify the explicit 31-point obstruction by exact set incidence."""
from collections import Counter
from itertools import combinations
from functools import reduce
from operator import or_

def subsets(s):
    t=s
    while True:
        yield t
        if t==0:break
        t=(t-1)&s

def main():
    n=31
    U=(1<<n)-1
    def mask(indices):return reduce(or_, (1<<i for i in indices),0)
    core=(0,1,3,8,12,18)
    windows=[mask((j+i)%n for i in core) for j in range(n)]
    assert all((s&t).bit_count()==1 for s,t in combinations(windows,2))
    families=[]
    for j,s in enumerate(windows):
        mandatory=mask([j,(j+1)%n])
        families.append({t for t in subsets(s) if t.bit_count()<=1 or t&mandatory==mandatory})
    D=set.union(*families)
    assert len(D)==528 and all(s&t in D for s,t in combinations(D,2))
    F={U^s for s in D}
    assert all(s|t in F for s,t in combinations(F,2))
    balances=Counter()
    for window,expected in zip(windows,families):
        trace={s for s in D if s&window==s}
        assert trace==expected and len(trace)==23
        B=U^window
        assert B.bit_count()==25
        supersets=[A for A in F if A&B==B]
        for i in range(n):
            if B>>i&1:continue
            balance=sum(1 if A>>i&1 else -1 for A in supersets)
            assert balance==len(trace)-2*sum((s>>i)&1 for s in trace)
            balances[i]+=balance
    assert [balances[i] for i in range(n)]==[-2]*n
    print('31 windows, 528 union-closed sets, 31 monomial coefficients equal to one.')
    print('Right side minus left side = -2 for every one of the 31 coordinates.')

if __name__=='__main__':
    main()
