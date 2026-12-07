"""Check an explicit obstruction to arbitrary rank coefficients at codimension five."""
from itertools import combinations
from collections import Counter
from math import comb
here=__name__
def blocks(n):
 bs=[]
 for rest in combinations(range(1,n),3):
  a=(0,)+rest; d={ (x-y)%n for x in a for y in a if x!=y}
  if len(d)==12:
   for v,vd in bs:
    if vd.isdisjoint(d):return v,a
   bs.append((a,d))
def run(n,B):
 U=(1<<(2*n))-1
 def source(i):return 1<<(i%n)
 def sink(i):return 1<<(n+i%n)
 D={0}|{sink(i) for i in range(n)}|{source(i)|sink(i) for i in range(n)}
 layers={}
 for typ,block in enumerate(B):
  for shift in range(n):
   t,x,y,z=[(v+shift)%n for v in block]
   P=source(t)|sink(t)
   W=P|sink(x)|sink(y)|sink(z)
   assert W not in layers
   local={0,sink(t),sink(x),sink(y),sink(z)}
   for k in range(8):
    outside=(sink(x) if k&1 else 0)|(sink(y) if k&2 else 0)|(sink(z) if k&4 else 0)
    local.add(P|outside)
    if typ==0:local.add(sink(t)|outside)
   D.update(local);layers[W]=(5 if typ==0 else 7,typ,local)
 assert all(x&y in D for x in D for y in D)
 assert {i for i in range(2*n) if 1<<i not in D}==set(range(n))
 F={U^x for x in D};assert all(x|y in F for x in F for y in F)
 origin=[0]*(2*n)
 for W,(coef,typ,L) in layers.items():
  assert {X for X in D if X&W==X}==L
  score=[sum(1 if not X&(1<<k) else -1 for X in L) if W&(1<<k) else 0 for k in range(2*n)]
  assert (sum(score[:n]),sum(score[n:]))==((4,-6) if typ==0 else (-3,4))
  origin=[a+coef*b for a,b in zip(origin,score)]
 # Original two rank-coefficient sums directly: only B=U\W have nonzero weights.
 for k in range(2*n):
  lhs=rhs=0
  for A in F:
   for W,(coef,_,_) in layers.items():
    Bx=U^W
    if Bx&A!=Bx:continue
    if not (A>>k&1):lhs+=coef
    elif not (Bx>>k&1):rhs+=coef
  assert rhs-lhs==origin[k]
 assert origin==[-1]*n+[-2]*n
 uniform=[sum(comb(A.bit_count()-1,2*n-5) if A>>k&1 else -comb(A.bit_count(),2*n-5) for A in F) for k in range(2*n)]
 print('unit-coefficient score',Counter(uniform))
 scale=1+max(u//(-z) for u,z in zip(uniform,origin))
 assert all(u+scale*z<0 for u,z in zip(uniform,origin))
 print('strictly positive integer coefficients 1+scale*c; scale',scale,'scores',Counter(u+scale*z for u,z in zip(uniform,origin)))

 print(f'blocks={B}, n_indices={n}, ground={2*n}, degree={2*n-5}, family_size={len(F)}, nonzero_coefficients={len(layers)}')
 print(f'complement singletons absent exactly at the {n} sources; original differences RHS-LHS = {Counter(origin)}')
if __name__=='__main__':
 for n in range(25,34):
  X=blocks(n)
  if X:
   run(n,X);break
