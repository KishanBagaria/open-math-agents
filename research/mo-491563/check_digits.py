"""Cross-check the base-3 and base-2 descriptions against the exact recurrence."""
from collections import Counter

def ternary(n):
    ans = []
    while n:
        n,d = divmod(n,3)
        ans.append(str(d))
    return ''.join(ans[::-1])

def exact_one(n):
    w = ternary(n)
    if w.count('2') != 1:
        return False
    i = w.index('2')
    return i==0 or i==len(w)-1 or w[i-1]=='0'

a,b=1,1
counts=Counter()
examples={}
for n in range(2,10001):
    a,b=b,((2*n-1)*b+3*(n-1)*a)//n
    assert (b%9 in (3,6))==exact_one(n),(n,ternary(n),b%9)
    assert b%4==(1+2*(n//2).bit_count())%4
    t=b%27
    reason='unit' if t%3 else 'v≥3' if not t else 'v=1' if t%9 else 'v=2 and residue 18' if t==18 else 'v=2 and odd weight' if (n//2).bit_count()%2 else 'remaining normalized square'
    counts[reason]+=1
    if reason not in examples: examples[reason]=[n,ternary(n),b%27,b%4]
print(counts)
print(examples)
