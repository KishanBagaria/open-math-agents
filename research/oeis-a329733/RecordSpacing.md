# Consecutive strict records of A329733 have asymptotic ratio one

Write a(n) for the number counted in A329733. A strict record is an index j for which a(i) < a(j) for every i < j. For every real ε > 0 and all sufficiently large integers n, the open interval (n, (1 + ε)n) contains an odd-prime strict record. Consequently, if r₀ = 3 < r₁ < ⋯ are the positive strict record indices, then rᵢ₊₁ / rᵢ → 1.

## Proof

Two verified A329733 bounds suffice. For n ≥ 5000, all k ≤ n satisfy a(k) ≤ 2^(2n). For every prime p ≥ 972, we have a(p) ≥ 2^(2p − 1 − 2π(3p)). The first bound follows from the prime endpoint 3k for k ≥ 972, the composite count bound 2^(k+7) there, and the endpoint bound 4k for the remaining indices. For an endpoint m the count is at most 2^max(m − k − 1, 0), since both endpoints are compulsory.

Choose a positive integer d > 2/ε. For fixed 1 < A < B, the prime number theorem gives π(Bn) − π(An) ∼ (B − A)n / log n. Take A = 1 + 1/d and B = 1 + 3/(2d). For all sufficiently large n there is a prime p satisfying

> (1 + 1/d)n < p ≤ (1 + 3/(2d))n < (1 + 2/d)n.

Also π(3p) ≤ π(9n) = o(n). Thus n + π(3p) < p for all sufficiently large n. The integer exponent 2p − 1 − 2π(3p) is at least 2n + 1. Let j be the first index with a(j) ≥ 2^(2n+1). The prefix upper bound gives j > n and the prime lower bound gives j ≤ p < (1 + ε)n. Minimality makes j a strict record. The verified record exclusion makes this positive record an odd prime. [Prime number theorem, NIST DLMF 27.2.3](https://dlmf.nist.gov/27.2.E3)

The dyadic record theorem gives infinitely many positive records. Taking n = rᵢ large enough gives a record j with rᵢ < j < (1 + ε)rᵢ. The next record is at most j, so 1 < rᵢ₊₁ / rᵢ < 1 + ε. This proves the limit.

## Lean verification

`Asymptotic.lean` imports the verified `A329733DyadicRecords` and the project's pinned Mathlib. Its only prime-distribution premise is `ProportionalPrimes`. This says that for each positive integer d, every sufficiently large n has a prime in the open interval ((1 + 1/d)n, (1 + 2/d)n). The PNT argument above proves this premise mathematically.

Lean proves the required prime-counting upper estimate independently. For all k, y it proves kπ(y) + 2 ≤ 2y + 2^(k+1) from the primorial bound. Taking k = 20d and y = 9n gives dπ(9n) ≤ n as soon as n ≥ 2^(20d+1). The theorems `eventual_short_record_intervals` and `recordIndex_ratio_tendsto` take the one remaining prime interval statement as an ordinary argument. The latter uses the exact successive record indices and the real topology.

The project's Mathlib revision is `0df444a360eaa60ab8c11dca51a86af692955474`. It contains Chebyshev estimates and Bertrand's postulate. A search of that revision found no prime number theorem or prime-existence theorem for arbitrary fixed proportional intervals. Current Mathlib documents both `Nat.isEquivalent_primeCounting` and `Nat.eventually_exists_prime_mem_Ioc` in a later module. [Pinned L-series sources](https://github.com/leanprover-community/mathlib4/tree/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/NumberTheory/LSeries) · [Mathlib WeakPNT](https://leanprover-community.github.io/mathlib4_docs/Mathlib/NumberTheory/LSeries/WeakPNT.html)
