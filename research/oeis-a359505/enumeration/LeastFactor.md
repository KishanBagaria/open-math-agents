# How large must the smaller factor be?

For a prime $p$, write $m(p)$ for the smallest $a$ for which there is a $b$ satisfying $2\le a\le b<p$, $ab\equiv1\pmod p$, $\gcd(a,b)=1$, and both $a,b$ are squarefree. Set $m(p)=+\infty$ if the set is empty. The computation gives $m(p)\le70$ for all primes up to one billion except 2, 3 and 11, with equality only at $p=413928679$.

**Theorem.** For every $B\ge2$ there is an entire reduced residue class on which every prime $p$ has $m(p)>B$. Moreover,

$$
\limsup_{p\to\infty,\ p\ \mathrm{prime}}\frac{m(p)}{\log p}\ \ge\ \frac15 .
$$

Here $\log$ is natural and $m(p)$ is finite at every sufficiently large prime.

**The forbidden progression.** Let $M_B=4\operatorname{lcm}(1,\ldots,B)$. Take a prime $p\equiv-1\pmod{M_B}$. Then $p\ge M_B-1>B$. For each $2\le a\le B$, the integer $b_0=(p+1)/a$ lies strictly between 0 and $p$, and $ab_0=p+1$. Thus $b_0$ is the unique inverse of $a$ in that interval. But $4a\mid M_B\mid p+1$, so $4\mid b_0$. No such $a$ can have a squarefree inverse. Dirichlet's theorem supplies infinitely many primes in this class. The same exclusion argument works for composite moduli satisfying the congruence. The structural proof is formalized in [Obstruction.lean](Obstruction.lean).

**Size of a prime in the progression.** Let $p_B$ be its least prime. Xylouris's form of Linnik's theorem gives $p_B\le C M_B^5$ with an absolute constant $C$. The prime number theorem gives $\log M_B=\log4+\psi(B)=(1+o(1))B$, since the logarithm of the least common multiple counts every prime power up to $B$ with weight $\log p$. Thus $\log p_B\le(5+o(1))B$ while $m(p_B)>B$. Also $p_B\ge M_B-1\to\infty$, proving the displayed lower bound. This uses Xylouris's proved exponent 5 and does not require optimality of that exponent. [Xylouris, Bonn dissertation, 2011](https://d-nb.info/1017437416/34)

**Finiteness of the minimum.** Munsch and Shparlinski's proof of Theorem 1.4 constructs, in each invertible residue class modulo every sufficiently large prime $p$, squarefree integers $\ell_1\ell_2u$ where $1\le u\le p-1$ and the two primes $\ell_i$ are at most $2p^{1/4+\varepsilon}$. Fix $0<\varepsilon<1/4$ sufficiently small for their estimates. Then $1<\ell_1\ell_2<p$ for large $p$. Apply the construction in residue class 1. If $u=1$, the congruence would give $\ell_1\ell_2=1$, which is impossible. Squarefreeness of the full product makes $u$ and $\ell_1\ell_2$ squarefree and coprime. These two factors, ordered by size, therefore form an admissible pair. [Munsch and Shparlinski, §5.3, equations (5.14)–(5.17) and the exclusions following (5.17)](https://arxiv.org/pdf/1710.04705#page=30)

**An explicit prime with $m(p)=71$.** Take $p=4119017824214232780009583814399$. Direct arithmetic gives $p+1=13M_{70}$, so the forbidden progression rules out every $a$ through 70. The inverse of 71 below $p$ is $b=348086013313878826479683139245=5\cdot103\cdot313\cdot2159409493556740757961991$. These four factors are distinct primes and 71 is coprime to their product. A Lucas certificate proves primality for $p$ and all the factors. The exact-record theorem is proved in [InverseRecords.lean](InverseRecords.lean), and [Record71.py](Record71.py) checks the same example with Python integer arithmetic. This supplies one example beyond the computational interval. The least prime exhibiting 71 is undetermined.

**Project context.** Tanner Bahora introduced the squarefree-product witness reduction for Brennan's A359505 question, reported computer checks through $10^8$ and identified the application of Munsch and Shparlinski. The present package extends the numerical calculation to $10^9$, proves the exact maximum on that interval with an independent verifier, and gives the progression obstruction for the smaller factor. The obstruction concerns the inverse-pair construction. The original sequence conjecture remains open. [Prior project reduction](https://github.com/tannerbahora/open-math-agents/blob/9948b749f2b557e6ce4506cfa5569a5f5a58a220/reductions/oeis-a359505.R1.lean)
