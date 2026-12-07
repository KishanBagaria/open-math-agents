# How large can the first squarefree multiplier be?

For a prime $p$ let $m(p)$ be the least positive $k$ such that $1+kp$ is squarefree, has all prime factors below $p$, and is at most $p^2$. Such a $k$ exists for every $p\ge 2^{160}$ by the [explicit inverse-pair count](SquarefreeInversePairs.md). Throughout this note logarithms are natural.

**Theorem.** For any fixed $M\ge1$ and $a$ coprime to $M$,

$$\limsup_{p\to\infty,\ p\ {\rm prime},\ p\equiv a\pmod M}
  \frac{m(p)\log\log p}{\log p}\ \ge\ \frac{\zeta(2)}{10}.$$

The same lower bound holds for the least possible smaller coordinate of a squarefree-product inverse pair $2\le u,v<p$. Indeed $uv=1+kp$ implies $k<\min(u,v)$.

**Proof.** Fix $y\ge2$. Put $D=\operatorname{lcm}(M,\prod_{q\le y}q^2)$, with the product over primes. Choose a unit $c$ modulo $D$ lifting $a$ modulo $M$. Such a lift exists by the prime-power decomposition of $D$. Impose $p\equiv c\pmod D$. Each prime $q\le y$ rules out one residue class of $k$ modulo $q^2$ through $q^2\mid 1+kc$. In $1\le k\le K$ the number of multipliers left is $\delta_y K+O(D)$, where $\delta_y=\prod_{q\le y}(1-q^{-2})$. This follows by counting complete periods of length $D$.

For $K>D$ sufficiently large, the prime number theorem gives at least $K$ primes between $K$ and $3K\log K$. Assign a different one, $s_k$, to each remaining $k$. Impose $p\equiv-k^{-1}\pmod{s_k^2}$, so $s_k^2\mid 1+kp$. All these conditions are compatible by the Chinese remainder theorem and give a unit class modulo $Q=D\prod_k s_k^2$. For fixed $y$ and $M$,
$$\log Q\le(2\delta_y+o(1))K\log K.$$

Take the least prime $p$ in this class. Xylouris’s least-prime theorem gives $p\ll Q^5$. The multiplier $k=D$ survived the first stage. Its assigned prime therefore gives $1+Dp\ge s_D^2>K^2$, so $p\to\infty$ as $K\to\infty$. For large $K$ the large-prime existence theorem applies, and $m(p)>K$ because the first $K$ candidates all have a square divisor. [Xylouris, Theorem 1 (2018)](https://www.mathnet.ru/php/archive.phtml?jrnid=cheb&option_lang=eng&paperid=681&wshow=paper)

We have $\log p\le (10\delta_y+o(1))K\log K$. Since $(\log x)/x$ is decreasing for $x>e$, substituting this upper bound for $x=\log p$ shows that the stated limsup is at least $1/(10\delta_y)$. Let $y\to\infty$ and use Euler’s product for $\zeta(2)$.

This argument adapts the classical Chinese remainder construction for gaps between squarefree numbers to the multiplier search along a prescribed progression of prime moduli. The factor $1/5$ comes from selecting a prime in the constructed residue class. For the covering-modulus scale in the ordinary squarefree-gap problem see [Jiang, *The density of long runs of non-r-free integers*](https://arxiv.org/abs/2609.09221).

**A concrete obstruction below the analytic threshold.** Let $p=985895737343559946397597108328104114084420237687$. For this prime, $m(p)=30$. Every $1+kp$ with $1\le k\le29$ is divisible by a square, and $1+30p=53165711\cdot1420817351\cdot16136542740271\cdot24264529397403312181$. The exact example, including primality, is kernel-checked in [FixedMultipliers.lean](FixedMultipliers.lean). The qualitative subprogression construction is formalized in [CRTObstruction.lean](CRTObstruction.lean). The quantitative limsup proof above uses the cited least-prime theorem.
