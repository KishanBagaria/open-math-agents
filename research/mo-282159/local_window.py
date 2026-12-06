"""Exact modular reachability ending at an index congruent to zero."""
from math import gcd
import sys
def endpoint(e,m,d):
    M=1<<e
    states=set(range(M))
    for j in range(-m,0):
        g=gcd(j,M);s=M//g;I=pow(j//g,-1,s)
        nex=set()
        for x in states:
            a=x*(x+j+d)
            if a%g:continue
            y=a//g*I%s
            nex.update(range(y,M,s))
        states=nex
    return states
if __name__=='__main__':
 for e in range(1,int(sys.argv[1])+1):
    M=1<<e
    for m in range(1,M):
        bad=next(((d,x) for d in range(M) for x in endpoint(e,m,d) if x*(x+d)%M),None)
        if bad is None:
            print(e,m,'all offsets pass',flush=True);break
    else:print(e,'all windows failed',bad,flush=True)
