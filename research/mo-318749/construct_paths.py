"""Build actual integer witnesses along selected mixed-modulus paths.

Each path edge has its own representative, regenerated and independently checked
from a prime factorization. Invoke with --witnesses for the full factorizations.
"""
import argparse
from collections import Counter, deque
from functools import lru_cache
from math import gcd, lcm, prod

from MOCheckModuli import prime


def factor(n):
    assert n >= 1
    factors = {}
    d = 2
    while d * d <= n:
        while n % d == 0:
            factors[d] = factors.get(d, 0) + 1
            n //= d
        d += 1
    if n > 1:
        factors[n] = 1
    return factors


def crt(rows):
    x, m = 0, 1
    for a, mod in rows:
        assert gcd(m, mod) == 1
        x += m * ((a - x) * pow(m, -1, mod) % mod)
        m *= mod
    return x


def normalized_lift(r, d, m):
    partial = m // d
    base = r // d
    while gcd(base, m) != 1:
        base += partial
    assert d * base % m == r
    return base % m


def first_prime(residue, m, used):
    p = residue % m
    while p in used or not prime(p):
        p += m
    used.add(p)
    return p


def edge(factors, r, m, label, trace):
    for p, e in factors.items():
        assert prime(p) and 0 < e
    n = prod(p**e for p, e in factors.items())
    assert n % m == r
    phi = prod(p**(e-1)*(p-1) for p, e in factors.items())
    sigma = prod((p**(e+1)-1)//(p-1) for p, e in factors.items())
    s = (phi + sigma - n) % m
    trace.append((r, s, label, dict(sorted(factors.items()))))
    return s


def from_residues(d, prescriptions, m, r, label, trace):
    lengths = {len(row) for row in prescriptions.values()}
    assert len(lengths) == 1
    factors = Counter(factor(d))
    used = set(factors)
    for i in range(lengths.pop()):
        residue = crt((row[i], mod) for mod, row in prescriptions.items())
        assert gcd(residue, m) == 1
        factors[first_prime(residue, m, used)] += 1
    return edge(factors, r, m, label, trace)


def cleanup(r, m, mods, trace):
    while True:
        d = gcd(r, m)
        bad = [p for p in factor(d) if p % 2]
        if not bad:
            return r
        p = max(bad)
        u = normalized_lift(r, d, m)
        local = [-1, -u] if -u % p != 1 else [-1, -1, u]
        if len(local) == 2:
            local += [-1, -1]
        other = [1, -1, -u] + [1] * (len(local) - 3)
        s = from_residues(d, {v: local if q == p else other for q, v in mods.items()},
                          m, r, "remove odd gcd factor", trace)
        e = gcd(s, m)
        assert e == d // p
        v = normalized_lift(s, e, m)
        t = from_residues(e, {vmod: [1, -1, -v] for vmod in mods.values()},
                          m, s, "restore other coordinates", trace)
        assert t == -s % m and t % (m // mods[p]) == r % (m // mods[p])
        r = t


def dyadic_route(start, mod):
    rev = [[] for _ in range(mod)]
    for r in range(2, mod, 2):
        h = r & -r
        for w in range(r // h, mod, mod // h):
            s = (3*(h//2)-1)*(w+1) % mod
            rev[s].append((r, w))
    found = {0: None}
    queue = deque([0])
    while start not in found:
        s = queue.popleft()
        for r, w in rev[s]:
            if r not in found:
                found[r] = (s, w)
                queue.append(r)
    r = start
    while r:
        s, w = found[r]
        yield r & -r, w, s
        r = s


@lru_cache(maxsize=None)
def field_words(q):
    seen = {(1, 1): ()}
    queue = deque([(1, 1)])
    while queue:
        x, y = queue.popleft()
        for t in range(2, q):
            pair = (x * t * pow(2, -1, q) % q, y * (t - 1) % q)
            if pair not in seen:
                seen[pair] = seen[x, y] + (t,)
                queue.append(pair)
    assert len(seen) == (q - 1)**2
    return seen


def to_square(r, m, mods, trace):
    d = mods[2]
    odd = m // d
    u = normalized_lift(r, d, m)
    beta = -r % 3 if 3 in mods else 1
    assert beta in (1, 2)
    words = {}
    period = 1
    for q in mods:
        if q <= 3:
            continue
        b = next(i*i % q for i in range(1, q) if (r + beta*i*i) % q)
        phi_d = d // 2
        target = (-u % q, (r + beta*b)*pow(-2*phi_d, -1, q) % q)
        words[q] = field_words(q)[target]
        period = lcm(period, q - 1)
    length = max([2] + [len(w) for w in words.values()])
    length = (length + period - 1) // period * period
    rows = {d: [1, -1] + [1]*(length-1)}
    if 3 in mods:
        rows[mods[3]] = [1, -1, -u] + [1]*(length-2)
    for q, word in words.items():
        full = [-1, *word] + [2]*(length - len(word))
        mod = mods[q]
        original = full[-1]
        full[-1] = u*pow(prod(full[:-1]), -1, mod) % mod
        assert (original - full[-1]) % q == 0
        rows[mod] = full
    s = from_residues(d, rows, m, r, "steer to square type", trace)
    assert s % d == 0 and gcd(s, odd) == 1
    roots = [(0, d)]
    for q, mod in mods.items():
        if q > 2:
            roots.append((next(t for t in range(mod) if (beta*t*t-s) % mod == 0), mod))
    t = crt(roots) + m
    factors = Counter({p: 2*e for p, e in factor(t).items()})
    factors.update(factor(beta))
    z = edge(factors, s, m, "escape even residues", trace)
    assert z % 2 == 1
    return z


def path(m, r):
    mods = {p: p**e for p, e in factor(m).items()}
    trace = []
    r = cleanup(r, m, mods, trace)
    if 2 in mods and r % 2 == 0:
        dyadic = mods[2]
        odd = m // dyadic
        for h, w, target in dyadic_route(r % dyadic, dyadic):
            residue = crt([(w, dyadic), (r*pow(h, -1, odd), odd)])
            p = first_prime(residue, m, set())
            r = edge({2: h.bit_length()-1, p: 1}, r, m, "semiprime", trace)
            assert r % dyadic == target
            r = cleanup(r, m, mods, trace)
        r = to_square(r, m, mods, trace)
        r = cleanup(r, m, mods, trace)
    assert gcd(r, m) == 1
    return trace


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--witnesses", action="store_true")
    args = parser.parse_args()
    for m, r in [(14400, 1100), (100800, 36750), (1108800, 41118),
                 (13547520, 2709576), (12375, 0), (32768, 2)]:
        trace = path(m, r)
        assert trace and trace[0][0] == r
        print(f"M={m}, start={r}, path length {len(trace)}, "
              f"terminal unit {trace[-1][1]}")
        if args.witnesses:
            for u, v, kind, factors in trace:
                witness = " ".join(f"{p}^{e}" for p, e in factors.items())
                print(f"  {u} -> {v} [{kind}], n = product of {witness}")
