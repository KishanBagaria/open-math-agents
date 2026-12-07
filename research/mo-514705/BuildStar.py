"""Build or independently replay the finite coefficient certificates for the one-center trace."""
from math import lcm
from fractions import Fraction as Q
from pathlib import Path
import sys,json,subprocess,re
folder=Path(__file__).resolve().parent

def types():
 for s in range(6):
  for c in range(2):
   for l in range(6-s-c):
    for h in range(6-s-c-l):
     yield s,c,l,h

def make(case,branch):
 s,c,l,h=case
 layout=['source']*s+['center']*c+['low']*l+['high']*h+['pad']*(5-s-c-l-h)
 center=s if c else 5
 vals={}
 def put(name,pairs):
  row=[0]*33
  for i,k in pairs:row[i]+=k
  vals[name]=row
 put('K',[(32,1)])
 for v in range(32):
  put('L'+str(v),[(v,1)]);put('H'+str(v),[(v,-1),(32,1)])
  if v==0 or v.bit_count()==1 and layout[v.bit_length()-1] in ('center','low','high'):
   put('Y'+str(v),[(v,1),(32,-1)])
  if any(v>>i&1 and (g=='pad' or g=='source' and not(v>>center&1)) for i,g in enumerate(layout)):
   put('N'+str(v),[(v,-1)])
  if c:
   for i,g in enumerate(layout):
    if g not in ('source','low','high') or v!=(1<<i|1<<center):continue
    put('F'+str(v),[(v,-1)] if g=='low' else [(v,1),(32,-1)])
  for u in range(v):
   if v&u not in (v,u):
    put(f'C{v}_{u}',[(32,1),(u&v,1),(v,-1),(u,-1)])
 for i,flag in branch:put('B'+str(i),[(i,1),(32,-1)] if flag else [(i,-1)])
 weights={'source':23,'center':6,'low':12,'high':11,'pad':0}
 obj=[sum((-1 if mask>>i&1 else 1)*weights[g] for i,g in enumerate(layout)) for mask in range(32)]+[0]
 return vals,obj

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

def expr(row,vs):
 a=[f'(* {v} {x})' for v,x in zip(row,vs) if v]
 return '(+ '+' '.join(a)+')' if a else '0'

def solve(q):return subprocess.run(['z3','-in'],input='\n'.join(q),text=True,capture_output=True).stdout
def search(case,path):
 vals,obj=make(case,path);vs=[f'v{i}' for i in range(32)]+['1']
 q=['(set-option :produce-unsat-cores true)','(set-logic QF_LRA)']+[f'(declare-const {x} Real)' for x in vs[:-1]]
 q+=['(assert (! (>= '+expr(row,vs)+' 0) :named '+k+'))' for k,row in vals.items() if k!='K']
 q+=['(assert (! (< '+expr(obj,vs)+' 0) :named g))','(check-sat)','(get-unsat-core)','(get-value ('+' '.join(vs[:-1])+'))']
 res=solve(q)
 if res.startswith('sat\n'):
  model=dict((n,rat(v)) for n,v in sx_reduce(res[res.index('((v0'):]))
  cand=[(abs(model[x]-Q(1,2)),i) for i,x in enumerate(vs[:-1]) if 0<model[x]<1]
  assert cand,(case,res)
  i=min(cand)[1]
  return [i,search(case,path+[(i,0)]),search(case,path+[(i,1)])]
 assert res.startswith('unsat\n'),res
 cs=sx_reduce(res.splitlines()[1]);found=[k for k in cs if k!='g']+['K'] if 'g' in cs else list(vals)
 zs=['z'+str(i) for i in range(len(found))]
 q=['(set-logic QF_LRA)']+[f'(declare-const {z} Real)\n(assert (>= {z} 0))' for z in zs]
 q+=['(assert (= '+expr([vals[k][j] for k in found],zs)+' '+str(obj[j])+'))' for j in range(33)]
 q+=['(check-sat)','(get-value ('+' '.join(zs)+'))'];du=solve(q);assert du.startswith('sat\n'),(cs,du)
 model={k:rat(v) for k,v in sx_reduce(du[du.index('('):])}
 nums=[model[z] for z in zs];scale=lcm(*(n.denominator for n in nums))
 return {'d':scale,'a':[[k,int(n*scale)] for k,n in zip(found,nums) if n]}

def verify(case,certificate,path=()):
 vals,obj=make(case,path)
 if isinstance(certificate,list):
  i,a,b=certificate
  assert type(i)==int and 0<=i<32 and all(i!=j for j,_ in path)
  return verify(case,a,path+((i,0),))+verify(case,b,path+((i,1),))
 scale=certificate['d'];terms=certificate['a']
 assert type(scale)==int and scale>0
 assert all(k in vals and type(n)==int and n>=0 for k,n in terms)
 assert all(sum(vals[k][j]*n for k,n in terms)==scale*obj[j] for j in range(33))
 return 1

if __name__=='__main__':
 file=folder/'OneCenter.json'
 if '--build' in sys.argv:
  cases=[]
  for case in types():cases.append([case,search(case,[])])
  file.write_text(json.dumps(cases,separators=(',',':'))+'\n')
 cases=json.loads(file.read_text());assert [tuple(p) for p,_ in cases]==list(types())
 print('Verified',len(cases),'window types and',sum(verify(p,cert) for p,cert in cases),'terminal inequalities.')
