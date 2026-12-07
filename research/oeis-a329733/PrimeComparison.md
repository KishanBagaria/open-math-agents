# A329733 increases between successive large primes, with one explicit possible exception

Let a(n) count the subsets of [n, A329732(n)] that contain both endpoints and have cube product, as in Peter Kagey’s record-position conjecture. [OEIS A329733](https://oeis.org/A329733) · [OEIS A329732](https://oeis.org/A329732)

Let p < q be consecutive primes and p ≥ 2²⁰. Then a(q) > a(p) unless q = p+2 and all four numbers (3p+1)/2, (3p+5)/2, 3p+2, 3p+4 are prime. The exceptional pattern consists of three pairs of twin primes. For the argument below, the only prime gap estimate needed is the previously verified existence of a prime in (4t,6t] for t ≥ 65536. All other estimates concern finite subsets. We use the endpoint formula at primes, the prime lower bound, the composite upper bound, and the binomial prime-interval theorem from the earlier verified A329733 work. The prime endpoint construction is credited to Jinyuan Wang in OEIS A329732. [Accepted direct Lean proof, PR 218057](https://github.com/lefttosolve2/open-math-agents/pull/218057) · [Supporting paper and Lean sources](https://github.com/KishanBagaria/open-math-agents/tree/d52dca2e91a565ab101a82227ce0f0ad1d3825ef/research/oeis-a329733)

This theorem compares counts at successive primes. Verifying the isolated prime sextuples and the finite initial range would give the full converse, together with the verified exclusion of composite records.

## The shared subset count

Use additive notation [n] for the vector of prime valuations of n modulo 3. All vectors have order dividing 3. For any set U of optional positions write F(z) for the number of subsets T of U satisfying z + Σₜ∈T [t] = 0. Set t = [3].

Take t₀ = ⌈p/4⌉. The verified prime interval theorem gives q ≤ 6t₀ ≤ 1.51p. Both prime endpoints are 3p and 3q, with the three multiples of the starting prime compulsory. Their product has class [6]. Set

> U = {q+1, …, 3p−1} ∖ {2p, 2q}, and L = {p+1, …, q−1}.

At the start p, the multiples q and 2q, when present, are forbidden because 3q > 3p and fewer than three single multiples cannot cancel the q-valuation. Thus a(p) is exactly Σ F(z_S), summed over subsets S of L, with z_S = [6] + Σₙ∈S [n]. At the new prime q, use optional positions U and {3n : n ∈ L}. Each triple of compulsory positions has already been removed. The additional positions e considered below are in (3p,3q), with 3 ∤ e, e ≠ 2q, so have not been used. For any one such e,

> a(q) ≥ Σ [F(z_S + |S|t) + F(z_S + |S|t + [e])].

This only restricts which new subsets we count. It applies even when additional old-prime multiples become available at the new start.

## Six optional positions control shifts by [3]

For each integer s in (p/675, p/650], all six positions

> 1029s, 1125s, 1331s, 1536s, 1728s, 1944s

belong to U. The smallest exceeds 1.51p and the largest is less than 3p. Every coefficient has a nontrivial cube divisor, excluding the cube-free integers 2p and 2q. The ratio of consecutive coefficients exceeds 675/650, so all the blocks for different s are disjoint. Their residues are [s] plus two copies of each of 0, t, 2t. The identities for the coefficients are 3·7³, 9·5³, 11³, 3·8³, 12³, 9·6³.

Classify the 64 subsets of a block by its size modulo 3. In the three t-directions the rows have multiplicities (10,6,6), (7,7,7), (7,7,7). Fix a source vector z and first omit this block. Let Aᵢ = F₀(z+it), and let B and C be the analogous triples for shifts by [s] and 2[s]. After restoring the block the new triple is 4Aᵢ + 6ΣA + 7ΣB + 7ΣC. Its total mass is at least 22ΣA, and its pairwise differences are exactly four times those of A. Applying this to m = ⌊p/650⌋−⌊p/675⌋ blocks gives, uniformly for all z,

> |F(z+it)−F(z+jt)| ≤ ρ Σₖ F(z+kt), where ρ = (2/11)ᵐ.

Thus max/min over the three values is at most (1+2ρ)/(1−2ρ) whenever their sum is positive. This follows from max ≤ (1+2ρ)Σ/3 and min ≥ (1−2ρ)Σ/3. The 64-mask enumeration and induction on arbitrary base counts are kernel-checked in Gadget.lean.

## A lower bound for an extra branch

Two optional positions both of class v give coverage (1,2,1) in the three v-directions. More generally two classes independently equal to v or −v have a rotation of these multiplicities. Consequently, on all target classes, F(z+v) ≥ F(z)/2 and F(z−v) ≥ F(z)/2, regardless of all other positions.

If r is prime and r ≤ p/512, put J = (q/r)^(1/3) ≥ 8 and use the two integers rj³, j = ⌊J⌋+1 and ⌊J⌋+2. They belong to (q,3p) since r(J+2)³ ≤ (5/4)³q ≤ (5/4)³·1.51p < 3p. Their cube factors exclude 2p and 2q. This gives the factor 1/2 for shifting either way by [r].

For p/512 < r < p, suppose two consecutive multiples ur, (u+1)r are in U, with u+1 ≤ 776. Such multiples are verified below for every required r. Here r > 2048, while every prime factor of u or u+1 is ≤ 776 < p/512. Remove the two multiples, calling the count of the remaining choices B. Each small prime ℓ dividing u(u+1) still has both pure-class witnesses ℓj³. Otherwise r would divide j, and the removed multiple would be divisible by r³, contrary to u+1 < r. Hence B is comparable within factor 2 in each ℓ-direction.

For each of the four selection masks for these two removed multiples, choose one mask whose size is one smaller modulo 3. Every mask has at most two preimages (the size classes contain 1,2,1 masks). This compensates a +[r] shift in the target. The remaining shift is a sum of [u] and [u+1] with coefficients −1, 0 or 1. It involves at most eight distinct small prime directions because each integer ≤ 776 has at most four distinct prime divisors (2·3·5·7·11 > 776). Summing B over the four masks costs at most 2⁹, including the factor 2 for their preimages. Choosing a mask of size one greater handles −[r]. It follows that F(z ± [r]) ≥ 2⁻⁹ F(z).

In particular suppose all prime factors of e are less than p and the preceding two-multiple condition holds for its large prime factors. Write b = ⌊log₂p⌋ ≥ 20, so e < 3q < 5p < 2^(b+4). There are at most b+4 prime factors counted with multiplicity. At most two can exceed p/512 since (p/512)³ > 5p. Each exponent modulo 3 costs zero or one shift in a signed prime direction. With the harmless overestimate W = b+22, we obtain

> F(z+[e]) ≥ 2⁻ᵂ F(z) for every z.

To check the constant, m ≥ p/17550 − 1. For b ≥ 20, 2ᵇ/17550 − 1 ≥ b+25. It holds at 20, and the left side increases by more than one at each step. Thus ρ < 2⁻ᵐ ≤ 2⁻⁽ᵂ⁺³⁾. In particular 4ρ·2ᵂ < 1−2ρ. This makes (1+2ρ)/(1−2ρ) strictly smaller than 1+2⁻ᵂ. For each z with F(z)>0 and every integer k,

> F(z+kt) + F(z+kt+[e]) ≥ (1+2⁻ᵂ)F(z+kt) > F(z).

Positive a(p) ensures at least one positive summand. Summing proves a(q) > a(p).

## Finding e and its two multiples

* If q ≤ 1.2p and q−p ≥ 4, the open interval (3p,3q) includes a multiple e of 4 that is not divisible by 3. Indeed its endpoints are divisible by 3 and its length is at least 12; there is a representative of 4 or 8 modulo 12 strictly inside. Then e ≠ 2q and every prime factor of e is less than p, because e/4 < 0.9p and 2 < p.
* If 1.2p < q ≤ 1.51p, the interval has length greater than 24. Choose a multiple e of 8 not divisible by 3. It differs from 2q and its prime factors are at most max(2,e/8) < 0.57p.
* If q = p+2, the four optional nonmultiples of 3 are 3p+1, 3p+2, 3p+4, 3p+5, all distinct from 2q. If any has all its prime factors less than p, choose it. Conversely, none is divisible by p, and any factor larger than p leaves a cofactor of at most three; divisibility by 3 is excluded. Thus the failure of all four choices is precisely the four primality conditions in the theorem.

To check multiples, first let q ≤ 1.2p. For r > q/2 use 2r and 3r, which lie strictly between q and 3p since r < p. For r ≤ q/2 take u = ⌊q/r⌋+1. The second multiple is at most q+2r ≤ 2q < 3p. In both cases when r > p/512 we have u+1 ≤ q/r+2 ≤ 1.51·512+2 < 776. In the wider range 1.2p < q ≤ 1.51p, the chosen e only needs r < 0.57p, so q+2r < 2.65p and the same first two multiples work. Neither can equal 2p or 2q, because the prime r exceeds 2 and is distinct from p,q. This verifies every condition used above.

## What remains

The remaining sign question is universally quantified over all parameters at which the six linear forms are prime. No bound on the parameter is known, and infinitude of such prime sextuples is open. A finite search can settle individual examples such as p = 180179 and 309539, while the full converse requires a sign argument valid throughout the exceptional family. At a twin-sextuple all four extras independently carry an uncancellable prime and are unusable. The comparison is exactly F([6]+[3(p+1)]) versus F([6]+[p+1]). The six-position bound makes these values very close but leaves the sign open. In particular, closeness alone supplies neither a counterexample nor an injection giving a strict record. The present manuscript proves the classification mathematically. The six-position cancellation, both two-position comparison lemmas, and the final implication from the local comparison to the exact record theorem were checked in Lean 4.33.1. Formalizing the selection and placement of the witnesses in the A329733 intervals and connecting those counts to the local comparison remains.

## Strict record indices and a density bound

For every prime q ≥ 2²², its count exceeds every earlier a(k), with just one possible exception: k = q−2 when the six primes above all occur. To see this, apply the elementary bound 21π(3q)+2 ≤ 6q+2²² from the previously verified primorial estimate. Thus π(3q) ≤ q/3 and the lower exponent for a(q) is at least 4q/3−1. This exceeds 2⌊100q/151⌋, because 4/3−200/151 = 4/453 and q ≥ 2²². The prefix upper bound a(k) ≤ 2^(2n) for k ≤ n, n ≥ 5000, covers k up to this cutoff. For k above it, every composite has a(k) ≤ 2^(k+7) < a(q). Every prime p above the cutoff satisfies p ≥ 2²⁰ and q < 1.51p. The shared-subset proof above uses only this last ratio, so applies to all such prime pairs without any consecutiveness assumption.

In particular the number of primes q ≤ X which fail to be strict records is O(X/(log X)⁶), and the strict-record indices have relative density one in the primes. For p = q−2 write m = (p+1)/2. The six required primes are the values of 2m ± 1, 3m ± 1, 6m ± 1. These fixed primitive linear forms have six distinct rational roots. They are admissible because m ≡ 0 at any prime makes all values ±1. The classical upper-bound sieve for a fixed system of six such forms gives O(X/(log X)⁶). The record-density assertion follows on dividing by π(X) ∼ X/log X. [Green and Tao, “Restriction theory of the Selberg sieve, with applications”, equation (1.8)](https://jtnb.centre-mersenne.org/item/10.5802/jtnb.538.pdf#page=5) · [Prime number theorem](https://dlmf.nist.gov/27.2.E3)
