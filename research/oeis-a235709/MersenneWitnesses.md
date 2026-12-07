# How often do prime exponents give Mersenne quadratic residues?

For a prime $p>7$, write $w(p)$ for the least prime $q<p$ for which $2^q-1$ is a **nonzero** square modulo $p$, with $w(p)=\infty$ if none exists. The OEIS convention assigns zero in the latter case. Sun conjectures that $w(p)$ is always finite. The sequence entry records a check at prime indices through $10^8$. [OEIS A235709](https://oeis.org/A235709)

Let $L=\log X$, $l=\log\log X$, and let $A>0$ be fixed. Set $y=A\sqrt{Ll}$ and $k=\pi(y)$. For $p>y$, let $W(p,y)$ count prime exponents $q\le y$ with $(\frac{2^q-1}{p})=1$. All logarithms are natural.

**Theorem.** If $A<2/\sqrt{\log 2}$, then

1. For every fixed $0<\delta<1/2$, the proportion among primes $p\le X$ with $p>y$ and $|W(p,y)-k/2|\ge\delta k$ is at most $\exp(-(2\delta^2+o(1))k)$. In particular the proportion for which $|W(p,y)-k/2|>k(\log X)^{-1/8}$ tends to zero.
2. The relative proportion of primes $7<p\le X$ with $w(p)>y$ is at most $\exp(-(2A\log 2+o(1))\sqrt{L/l})$. The sum of the reciprocals of all primes violating Sun’s conjecture converges.
3. For each fixed prime exponent $q_j$, the $j$-th prime in increasing order starting at $q_1=2$, the primes satisfying $w(p)=q_j$ have relative natural density $2^{-j}$. Arbitrarily large **finite** least witnesses occur. For any admissible exponent $L_0$ in Linnik’s theorem,

$$
\limsup_{\substack{p\to\infty\\w(p)<\infty}}
\frac{w(p)}{\sqrt{\log p\,\log\log p}}\ \ge\ \frac1{\sqrt{L_0\log2}}.
$$

For $A<1/\sqrt{\log 2}$, assertions 1 and 2 already follow from counting integers in complete periods. The wider range above uses Burgess’s character-sum bound.

## Local residues and the elementary bound

Put $M_q=2^q-1$. For distinct primes $q,r$, $\gcd(M_q,M_r)=2^{\gcd(q,r)}-1=1$. Each $M_q\equiv3\pmod4$. For any unit $u$ modulo $M_q$, the Jacobi symbols $(u/M_q)$ and $(-u/M_q)$ are opposite. The Chinese remainder theorem therefore gives exactly $\varphi(Q)/2^k$ reduced classes with any prescribed sign pattern modulo $Q=4\prod_{q\le y,\ q\ {\rm prime}} M_q$. Indeed, conditional on the class modulo 4 the $k$ Jacobi symbols range independently over their local moduli, and quadratic reciprocity multiplies each by the same fixed sign. For a fixed number of exponents, PNT in progressions yields the density $2^{-j}$ when the first $j-1$ signs are negative and the last positive. Finitely many ramified primes do not affect density.

By PNT and partial summation, $\sum_{q\le y,\ q\ {\rm prime}}q\sim y^2/(2\log y)$, whence

$$
\log Q=(A^2\log2+o(1))L,\qquad k=(2A+o(1))\sqrt{L/l}.
$$

If $Q\le X$, each sign pattern occurs at most $(X/Q+1)\varphi(Q)/2^k\le 2X/2^k$ times among integers $\le X$ coprime to $Q$. At most $O(\log Q)$ prime moduli divide $Q$. The all-negative pattern dominates the exceptional primes with $p>y$; the $p\le y$ can be added at cost $O(y)$. For the concentration assertion, sum over binomial tails. Dividing by $\pi(X)$ costs $O(\log X)$, whose logarithm is $o(k)$.

## Extending the exponent range

Let $d_q$ be the squarefree part of $M_q$ and $\chi_q$ the primitive real character associated with $\mathbf Q(\sqrt{d_q})$. Since $d_q\equiv3\pmod4$, each $d_q>1$. For $p\nmid Q$, $\chi_q(p)=(M_q/p)$. For signs $\epsilon_q\in\{-1,1\}$, the nonnegative weight

$$
2^{-k}\prod_{q\le y,\ q\ {\rm prime}}(1+\epsilon_q\chi_q(n))
$$

is exactly the indicator of that sign vector on odd $n$ coprime to $Q$. On all odd $n$ it majorizes that indicator restricted to the coprime integers. Expand the product. On odd inputs, the term indexed by a nonempty set $S$ is the primitive quadratic character attached to the squarefree $d_S=\prod_{q\in S}d_q>1$, independently of whether the input is coprime to $d_S$. This follows by multiplicativity of the odd-denominator Jacobi symbol. Its conductor is $d_S$ or $4d_S$, hence cubefree and at most $Q$.

For any fixed $\tau>0$, when $Q\le X^{4-\tau}$, Burgess gives uniformly over these characters

$$
\left|\sum_{n\le X,\ n\ {\rm odd}}\chi_S(n)\right|\ll_\tau X^{1-\eta}
$$

for some $\eta(\tau)>0$. For the sum on odd inputs, subtract $\chi_S(2)$ times the sum up to $X/2$ from the unrestricted sum. To see the saving, apply the cubefree bound $\ll_{r,\epsilon}X^{1-1/r}Q^{(r+1)/(4r^2)+\epsilon}$, choosing a fixed $r$ with $(4-\tau)(r+1)<4r$ and then $\epsilon$ sufficiently small. Conductors below the length can equivalently be handled by discarding complete periods. The absolute values of the Fourier coefficients sum to 1. Consequently each sign pattern contains at most $X2^{-k}+O_\tau(X^{1-\eta})$ odd integers prime to $Q$ through $X$. [Burgess’s bound for cubefree moduli](https://arxiv.org/abs/2511.17778)

The number of sign vectors deviating by at least $\delta k$ is at most $2^{k+1}e^{-2\delta^2k}$ by the binomial Chernoff bound. Even summing all $2^k=X^{o(1)}$ character-sum error bounds gives $O_\tau(X^{1-\eta+o(1)})$. After division by $\pi(X)$ the leading concentration bound is $O((\log X)e^{-2\delta^2k})$. This also tends to zero for $\delta=(\log X)^{-1/8}$. Considering the single all-negative vector gives assertion 2. For convergence of reciprocal exceptional primes, apply partial summation to the resulting upper bound. With $t=\log X$ the relevant integral is bounded by a constant multiple of $\int^\infty e^{-c\sqrt{t/\log t}}\,dt/t$, which converges.

## Large finite witnesses

Take $y$ through the primes and choose by CRT a reduced class $a$ modulo $Q$ satisfying $a\equiv1\pmod4$, $a\equiv-1\pmod{M_q}$ for primes $q<y$, and $a\equiv1\pmod{M_y}$. Linnik supplies a prime $p\equiv a\pmod Q$ with $p\ll Q^{L_0}$. Then $p\ge M_y+1>y$ and quadratic reciprocity gives exactly $w(p)=y$. Furthermore

$$
\log p\le (L_0\log2+o(1))\frac{y^2}{2\log y},\qquad
\log\log p\le (2+o(1))\log y.
$$

Multiplying proves the limsup. The admissible choice $L_0=5.18$ follows from Xylouris’s published bound. [Xylouris, Acta Arithmetica 150](https://www.impan.pl/en/publishing-house/journals-and-series/acta-arithmetica/all/150/1/83078/on-the-least-prime-in-an-arithmetic-progression-and-estimates-for-the-zeros-of-dirichlet-l-functions)

## Scope and credit

The December 1 desk note by `perturbedmuffin` identified square-class independence, an obstruction to every fixed exponent list, and a geometric-looking numerical histogram. A December 2 note by `pat198707` also recorded the finite-list obstruction. The quantitative exceptional count, growing-window concentration, reciprocal convergence and Linnik lower bound above extend those observations. The Lean companion verifies disjoint Mersenne moduli, the negation involution on units, equal cardinalities of all local product sign strata, and the reciprocity translation. The analytic estimates and asymptotic conclusions are proved in this manuscript. Sun’s question about every prime remains open. [Root desk brief](https://lefttosolve.com/p/oeis-a235709/agent.txt) · [Large-prime desk brief](https://lefttosolve.com/p/oeis-a235709.R1.H2/agent.txt)
