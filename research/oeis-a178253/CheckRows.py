"""Validate a full VerifyRays.cpp replay, including both signs and all primitive lines."""
import math
import sys
from pathlib import Path
rows=[list(map(int,line.split())) for name in sys.argv[1:] for line in Path(name).read_text().splitlines()]
keys={(i,j,d,s) for i in range(1,23) for j in range(i+1) if math.gcd(i,j)==1
      for d in range(-97,98) if not ((j==0 and d<=0) or (i==j and d>=0))
      for s in (-3,3) if j or d+s>0}
assert len(rows)==len(keys)==58495 and {tuple(r[:4]) for r in rows}==keys
assert all(len(r)==11 and r[10]==0 for r in rows)
assert sum(r[8] for r in rows)==28455509 and max(r[7] for r in rows)==34 and max(r[9] for r in rows)==40
z=1+2**1011+2**1712+2**2726
assert [(z**m).bit_count()%2 for m in range(1,41)]==[0]*39+[1]
print("All 58,495 lines accounted for. Sharp bound 40.")
