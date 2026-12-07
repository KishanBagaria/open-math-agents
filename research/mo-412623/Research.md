# Initial multiplication runs in Recamán’s decimal digit-count iteration

For a positive integer $x$, write $d(x)$ for its number of decimal digits. Recamán's map sends $x$ to $x/d(x)$ when $d(x)\mid x$, and to $x d(x)$ otherwise. Let $R(x)$ be the number of initial consecutive multiplications, with $R(x)=\infty$ if division never occurs.

**Theorem.** For every fixed $L$, all sufficiently large prime seeds satisfy $R(p)\ge L$. For any $0<c<1/2$, put
$$
L(D)=\left\lfloor c\frac{\log D}{\log\log D}\right\rfloor
$$
for sufficiently large $D$, with natural logarithms. Every sufficiently large prime $p$ satisfies $R(p)\ge L(d(p))$. The same conclusion holds on a set of natural density one among all positive integer seeds. Each of the $L(D)$ multiplications strictly increases the value. Each multiplier is at least $D$, so after those steps the seed has grown by a factor of at least $D^{L(D)}$.

The formal files prove the fixed-length assertion for all sufficiently large primes and its explicit arithmetic criterion. The increasing-length and density assertions follow from the counting argument below. Eventual periodicity for each individual seed remains open.

## The obstruction at a division

Starting at a $D$-digit seed $x$, define a trial orbit by $u_0=x$, $d_i=d(u_i)$ and $u_{i+1}=d_i u_i$. The actual orbit agrees with it up to the first trial index with $d_i\mid u_i$.

Fix positive integers $L,h$, let $B=Lh$, and suppose $D\ge10$ and $D+B\le10^h$. For $i\le L$,
$$
D+i\le d_i\le D+ih.
$$
A multiplier of at least 10 adds at least one digit, and a multiplier at most $10^h$ adds at most $h$ digits. Consequently $1\le d_i-d_j\le B$ whenever $j<i\le L$.

Write $P_i=\prod_{j<i}d_j$. If $d_i\mid xP_i$, then
$$
d_i\ \Bigm|\ x\prod_{j<i}(d_i-d_j).
$$
Reducing each factor modulo $d_i$ gives the assertion. The product of the differences is positive and at most $B^i$. The empty product at $i=0$ is 1. In particular
$$
\gcd(d_i,P_i)\le B^i,
$$
because this gcd also divides the product of the differences. If $x$ is prime with $x>D+B$, then $x$ is coprime to every $d_i$. Thus $B^L<D$ excludes division throughout the first $L$ steps.

## Counting the seeds that divide early

For fixed $D$, there are at most $2^i$ possible digit-count strings $(d_0,\ldots,d_i)$. Once $d_i$ is specified, the product $u_i d_i$ has either $d_i+d(d_i)-1$ or $d_i+d(d_i)$ digits. The starting digit count is fixed.

For one such string, put $m=d_i/\gcd(d_i,P_i)$. Division at its last index requires $m\mid x$, and $m\ge D/B^i$. Thus any interval of $M$ consecutive $D$-digit seeds contains at most $MB^i/D+1$ seeds dividing at the end of this particular string. Summing gives
$$
\#\{x\text{ in the interval}:R(x)<L\}
\le \sum_{i=0}^{L-1}2^i\left(\frac{MB^i}{D}+1\right).
$$

Choose $h=d(D)+1$ and $L=L(D)$. Then $h=O(\log D)$, $B=O((\log D)^2)$, and $D+B\le10^h$ for large $D$. Since $\log(2B)\le2\log\log D+O(1)$,
$$
(2B)^L\le D^{2c+o(1)}.
$$
In particular $B^L<D$ and $p>D+B$ for every sufficiently large $D$-digit prime $p$. For a whole decimal band, $M=9\cdot10^{D-1}$. Its exceptional proportion is at most $D^{-1+2c+o(1)}+2^L/M$, which tends to zero.

This gives natural density zero for the exceptional seeds. For $10^{D-1}\le X<10^D$, sum the bounds for all whole bands through $D$; their combined length is at most $10X$. Any finite initial segment is negligible, and the exceptional proportions in the remaining bands are uniformly small.

## Source and scope

Bernardo Recamán Santos posed the [eventual-periodicity question](https://mathoverflow.net/questions/412623/is-this-sequence-always-periodical). The [Left to Solve desk](https://lefttosolve.com/p/mo-412623) records observations of long excursions, periodic families of period 45 and bounds conditional on the period. The argument above controls initial growth uniformly in the seed length. The possibility of subsequent periodicity remains.

## Formal files and the two remaining questions

Growth.lean checks the reflected-product obstruction, the digit-length bounds and the finite sufficient condition for prime seeds. Asymptotic.lean proves that all sufficiently large primes satisfy the fixed-length growth theorem, and that the search for the first division has no uniform finite horizon on prime seeds.

The proposed reduction separates whether every multiplication-only orbit eventually reaches a division from whether the values attained just before divisions stay bounded for each divisible seed. Under the first hypothesis every orbit value is at most the next division value. Bounded division values therefore bound the full tail, and repetition in a finite set yields eventual periodicity. Conversely an eventually periodic trajectory is bounded, and a positive trajectory that never divides is strictly increasing (a digit count of 1 would divide any seed). Both intermediate assertions are consequently necessary for the original conjecture.

The script verify.py independently checks the product and gcd identities on 1,280 reproducible samples over five digit lengths. The verification log records the counts of sampled orbits that multiply for all of their first 12 steps.
