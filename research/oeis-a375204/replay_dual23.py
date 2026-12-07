"""Independent replay of the serialized dual DAG. No feasibility solver or dual search."""
import gzip,json
from pathlib import Path
from itertools import product
from math import gcd
import Axis23Certificate as G

def main():
    obj=json.loads(gzip.decompress(Path(__file__).with_name('axis23-dag.json.gz').read_bytes()))
    rows=obj['rows']; nodes=obj['nodes']; roots=iter(obj['roots']); p=23
    mats=G.matrices(p)
    basis=frozenset((tuple(normal),b) for normal,b in G.START)
    def check(root, eligible, premises):
        kind,*args=nodes[root]
        if kind=='B':
            row,minus,plus=args
            assert minus<root and plus<root
            v=tuple(rows[row][:3]); b=rows[row][3]; test=(v,b)
            assert test in eligible
            rem=eligible-{test}
            return (check(minus,rem,premises|{(tuple(-t for t in v),b)})+
                    check(plus,rem,premises|{test}))
        if kind=='Y':
            vec,d=args
            assert not eligible and d>0 and G.dot(vec,vec)<6*d*d
            assert all(G.dot(a,vec)>=b*d for a,b in premises)
            return [premises]
        assert kind in ('D','F')
        coeff=args[0]
        assert 1<=len(coeff)<=(3 if kind=='D' else 4)
        totals=[0]*4
        for row,mult in coeff:
            r=rows[row]
            assert mult>0 and (tuple(r[:3]),r[3]) in premises
            totals=[z+c*mult for z,c in zip(totals,r)]
        assert totals[3]>0
        if kind=='D': assert totals[3]**2>=6*sum(c*c for c in totals[:3])
        else: assert totals[:3]==[0,0,0]
        return []

    nonsq=set(range(1,p))-{t*t%p for t in range(p)}
    proj=[(1,a,b) for a,b in product(range(p),repeat=2)]+[(0,1,c) for c in range(p)]+[(0,0,1)]
    seeds=[]
    for v in proj:
        if G.dot(v,v)%p not in nonsq:continue
        mats1=G.representatives(v,mats,p)
        tests=frozenset((r,p) for M in mats1 for r in M)
        positive=check(next(roots),tests,basis)
        if positive:seeds.append((v,mats1,positive))
    assert [v for v,_,_ in seeds]==[(1,1,17),(1,13,13)]
    for v,mats1,initials in seeds:
        axes=[]
        for a,b in product(range(p),repeat=2):
            v2=(1,v[1]+p*a,v[2]+p*b)
            tests=set()
            for M in mats1:
                w=tuple(G.dot(q,v2)//p for q in M)
                for L in G.representatives(w,mats,p):
                    for r in G.mul(L,M):
                        if any(t%p for t in r):tests.add((G.canon_row(r),p*p))
            pos=[w for ini in initials for w in check(next(roots),frozenset(tests),ini)]
            if pos: axes.append(v2)
        assert axes==([(1,1,178)] if v==(1,1,17) else [(1,266,266)])
        print(v,'surviving lifts',axes)
    assert next(roots,None) is None
    print('Checked all', len(obj['roots']), 'roots, including every branch rule, dual weight, and premise membership.')

if __name__=='__main__':main()
