"""Generate with --build (Z3), or check with pure Python. All arithmetic is exact."""
from pathlib import Path
from fractions import Fraction as Q
from math import lcm,gcd
from functools import reduce
from itertools import product,permutations
import ast,json,re,sys,subprocess,gzip
folder=Path(__file__).resolve().parent
def canonical(edges):
 ans=[];h=len(edges)
 for p in permutations(range(h)):
  used={i:j for i,j in enumerate(p)}; ts=[None]*h
  for l,j in enumerate(p):ts[j]=p[edges[l]] if edges[l]<h else edges[l]
  for i,v in enumerate(ts):
   if v>=h:
    if v not in used:used[v]=len(used)
    ts[i]=used[v]
  ans.append(tuple(ts))
 return min(ans)
def enumerate_shapes():return sorted({canonical(es) for es in product(range(6),repeat=3) if all(i!=t for i,t in enumerate(es))})
def regimes():
 for edges in enumerate_shapes():
  for flag in (range(8) if edges in ((3,3,3),(3,3,4)) else [-1]):yield edges,flag
def make(edges,flag,w,mask,branch):
 tags=[i for i in range(len(w)-1) if mask>>i&1]; assert len(tags)<=5
 pos=[tags.index(i) if i in tags else 5 for i in range(len(w)-1)]
 weights=[w[tags[i]] if i<len(tags) else w[-1] for i in range(5)]
 values={}; 
 def row(name,entries):
  v=[0]*33
  for i,u in entries:v[i]+=u
  values[name]=v
 row('K',[(32,1)])
 for s in range(32):
  row('L'+str(s),[(s,1)]);row('H'+str(s),[(32,1),(s,-1)])
  def yes(tag):row(tag,[(32,-1),(s,1)])
  def no(tag):row(tag,[(s,-1)])
  if s==0 or s.bit_count()==1 and all(s!=1<<i for i in pos[:3]):yes('Y'+str(s))
  for l,t in enumerate(edges):
   a,b=pos[l],pos[t]
   if s>>a&1 and not s>>b&1:no('N'+str(s))
   if flag>=0 and a<5 and b<5 and s==((1<<a)|(1<<b)):
    (yes if flag>>l&1 else no)('F'+str(l))
  for u in range(s):
   if (s&u) in (s,u):continue
   row(f'C{s}_{u}',[(32,1),(s&u,1),(s,-1),(u,-1)])
 for i,v in branch:
  row('B'+str(i),[(32,-1),(i,1)] if v else [(i,-1)])
 objective=[sum((-1 if s>>i&1 else 1)*v for i,v in enumerate(weights)) for s in range(32)]+[0]
 return values,objective
def sx_reduce(expr):
 terms=re.findall(r'\(|\)|[^()\s]+',expr)
 def take():
  t=terms.pop(0)
  if t!='(':return t
  out=[]
  while terms[0]!=')':out.append(take())
  terms.pop(0);return out
 return take()
def rat(x):
 if isinstance(x,str):return Q(x)
 if x[0]=='/':return rat(x[1])/rat(x[2])
 if x[0]=='-':return -rat(x[1])
 raise ValueError(x)
def expr(row,vars):
 ts=[]
 for c,x in zip(row,vars):
  if c:ts.append(f'(* {c} {x})')
 return '(+ '+' '.join(ts)+')' if ts else '0'
def solve(text):
 return subprocess.run(['z3','-in'],input='\n'.join(text),text=True,capture_output=True,check=False).stdout
def search(edges,flag,weights,mask,path):
 vals,obj=make(edges,flag,weights,mask,path);vs=[f'v{i}' for i in range(32)]+['1']
 q=['(set-option :produce-unsat-cores true)','(set-logic QF_LRA)']+[f'(declare-const {x} Real)' for x in vs[:-1]]
 q+=['(assert (! (>= '+expr(row,vs)+' 0) :named '+k+'))' for k,row in vals.items() if k!='K']
 q+=['(assert (! (< '+expr(obj,vs)+' 0) :named g))','(check-sat)','(get-unsat-core)','(get-value ('+' '.join(vs[:-1])+'))']
 res=solve(q)
 if res.startswith('sat\n'):
  model=dict((n,rat(v)) for n,v in sx_reduce(res[res.index('((v0'):]))
  cand=[(abs(model[x]-Q(1,2)),i) for i,x in enumerate(vs[:-1]) if 0<model[x]<1]
  assert cand,(edges,flag,weights,mask,res)
  i=min(cand)[1]
  return [i,search(edges,flag,weights,mask,path+[(i,0)]),search(edges,flag,weights,mask,path+[(i,1)])]
 assert res.startswith('unsat\n'),res
 found=[k for k in sx_reduce(res.splitlines()[1]) if k!='g']+['K']
 # If the local constraints themselves conflict, scale the contradiction by the objective;
 # the displayed unsat core then may omit the goal. Solve the full primal dual in that case.
 if 'g' not in sx_reduce(res.splitlines()[1]):found=list(vals)
 zs=['z'+str(i) for i in range(len(found))]
 q=['(set-logic QF_LRA)']+[f'(declare-const {z} Real)\n(assert (>= {z} 0))' for z in zs]
 q+=['(assert (= '+expr([vals[k][j] for k in found],zs)+' '+str(obj[j])+'))' for j in range(33)]
 q+=['(check-sat)','(get-value ('+' '.join(zs)+'))'];du=solve(q);assert du.startswith('sat\n'),(found,res,du)
 model={k:rat(v) for k,v in sx_reduce(du[du.index('('):])}
 nums=[model[z] for z in zs];scale=lcm(*(n.denominator for n in nums))
 return {'d':scale,'a':[[k,int(n*scale)] for k,n in zip(found,nums) if n]}
def verify(edges,flag,w,mask,certificate,path=[]):
 vals,obj=make(edges,flag,w,mask,path)
 if isinstance(certificate,list):
  i,a,b=certificate;assert type(i)==int and 0<=i<32 and all(i!=j for j,_ in path)
  verify(edges,flag,w,mask,a,path+[(i,0)]);verify(edges,flag,w,mask,b,path+[(i,1)]);return
 scale=certificate['d'];terms=certificate['a'];assert type(scale)==int and scale>0
 assert all(k in vals and type(n)==int and n>=0 for k,n in terms)
 assert all(sum(vals[k][j]*n for k,n in terms)==scale*obj[j] for j in range(33))
def compute_weights():
 return {
  ((1, 0, 0), -1):[1, 1, 2, 2],
  ((1, 0, 3), -1):[6, 6, 7, 6, 9],
  ((1, 2, 0), -1):[2, 2, 2, 3],
  ((1, 2, 3), -1):[287, 309, 234, 162, 168],
  ((1, 3, 1), -1):[14, 9, 18, 9, 12],
  ((1, 3, 3), -1):[7, 5, 5, 2, 3],
  ((1, 3, 4), -1):[69, 52, 52, 36, 36, 38],
  ((3, 3, 3), 0):[2, 2, 2, 1, 1],
  ((3, 3, 3), 1):[234, 309, 403, 162, 168],
  ((3, 3, 3), 2):[309, 234, 403, 162, 168],
  ((3, 3, 3), 3):[11, 11, 14, 6, 7],
  ((3, 3, 3), 4):[309, 403, 234, 162, 168],
  ((3, 3, 3), 5):[11, 14, 11, 6, 7],
  ((3, 3, 3), 6):[14, 11, 11, 6, 7],
  ((3, 3, 3), 7):[16, 12, 16, 6, 9],
  ((3, 3, 4), 0):[3, 5, 6, 3, 3, 3],
  ((3, 3, 4), 1):[78, 103, 54, 54, 56, 56],
  ((3, 3, 4), 2):[103, 78, 54, 54, 56, 56],
  ((3, 3, 4), 3):[96, 96, 68, 54, 63, 63],
  ((3, 3, 4), 4):[54, 99, 78, 56, 54, 56],
  ((3, 3, 4), 5):[52, 69, 52, 36, 36, 38],
  ((3, 3, 4), 6):[69, 52, 52, 36, 36, 38],
  ((3, 3, 4), 7):[736, 736, 663, 414, 459, 507],
  ((3, 4, 5), -1):[13, 13, 13, 9, 9, 9, 10],
 }
def main():
 target=folder/'ThreeProofs.json.gz'
 if '--build' in sys.argv:
  ws=compute_weights();records=[]
  for es,fl in regimes():
   w=ws[es,fl]; ms=[m for m in range(1<<(len(w)-1)) if m.bit_count()<=5]
   certificates=[search(es,fl,w,m,[]) for m in ms]
   records.append([es,fl,w,certificates]);print(es,fl,len(ms),flush=True)
  with gzip.open(target,'wt') as f:json.dump(records,f,separators=(',',':'))
 with gzip.open(target,'rt') as f:records=json.load(f)
 assert [(tuple(es),fl) for es,fl,w,cs in records]==list(regimes());count=0
 for edges,fl,w,cs in records:
  k=max([2]+edges)+1
  assert len(w)==k+1 and all(type(x)==int and x>0 for x in w)
  masks=[m for m in range(1<<k) if m.bit_count()<=5];assert len(cs)==len(masks)
  for m,cert in zip(masks,cs):verify(edges,fl,w,m,cert);count+=1
 print(f'Verified {len(records)} graph/flag regimes and {count} marked windows.')
if __name__=='__main__':main()
