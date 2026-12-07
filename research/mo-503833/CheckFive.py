"""Check the actual period-five Cayley map in (Z/9)[z]/Phi_11, with exact divisions."""
from itertools import zip_longest

def reduce(a, modulus, f):
    a = [x % modulus for x in a]
    while a and a[-1] == 0:
        a.pop()
    while len(a) >= len(f):
        c = a[-1] * pow(f[-1], -1, modulus)
        j = len(a) - len(f)
        for k, u in enumerate(f):
            a[j+k] = (a[j+k] - c*u) % modulus
        while a and a[-1] == 0:
            a.pop()
    return a

def gcd3(a,b):
    while b:
        a,b=b,reduce(a,3,b)
    return [x * pow(a[-1], -1, 3) % 3 for x in a]

f = [1]*11
def mul(a,b):
    r = [0]*(len(a)+len(b))
    for k,u in enumerate(a):
        for j,v in enumerate(b):
            r[k+j] += u*v
    return reduce(r,9,f)
def add(a,b,t=1):
    return reduce([x+t*y for x,y in zip_longest(a,b,fillvalue=0)],9,f)

z = [0,1]
u,v = z,[1]
for _ in range(5):
    s,t = mul(u,u),mul(v,v)
    u,v = add(t,s,3),add(s,t,3)
r = add(u,mul(z,v),-1)
assert all(c % 3 == 0 for c in r)
scaled = [c//3 for c in r]
assert gcd3(scaled,f) == [1]
assert gcd3(v,f) == [1]
print("U-zV mod (9,Phi_11):",r)
print("gcd((U-zV)/3,Phi_11) mod 3: 1; gcd(V,Phi_11) mod 3: 1")
