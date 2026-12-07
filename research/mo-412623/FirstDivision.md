# Every multiplication-only digit-count trajectory reaches a division

Write $d(x)$ for the number of decimal digits of a positive integer $x$. Put $u_0=x$, $u_{i+1}=d(u_i)u_i$. For every positive seed, some $d(u_i)$ divides $u_i$. Consequently every positive trajectory of the original multiply-or-divide map takes the division branch infinitely often.

This is the first of two hypotheses in the [submitted reduction of Recamán's question](https://github.com/lefttosolve2/open-math-agents/pull/218721). Boundedness of the values at successive divisions is still needed for eventual periodicity.

### Three long progressions of digit counts

A one-digit seed already has $d(x)=1\mid x$. Otherwise $u_{i+1}\ge2u_i$, so the digit counts go to infinity. Choose an integer $r\ge10$ large enough that $d(x)<10^{144r-1}$. Set
$$
s=10^r,\qquad k=144r+1,\qquad T=10^k=10s^{144},\qquad
y=s^{64},\qquad M=10y+4 .
$$
Here $k+2\le s$, and $k$ is odd. For each $j\in\{k-2,k-1,k\}$ let $E=10^j$ and let $a$ be the first index with $d(u_a)\ge E$. The previous value has fewer than $E$ digits; multiplying by its digit count adds at most $j$ digits. Thus $E\le d(u_a)\le E+j$. In particular the first crossing for the smallest of the three thresholds is after the seed.

For $0\le t\le M$ let $d_t=d(u_{a+t})$ (local notation). Then
$$
 E\le d_t\le E+j+t(j+1).
$$
Indeed, the right side for $t=M$ is at most $2E$, since $M\le s^{65}$, $j+1\le s$ and $E\ge s^{143}$. Every multiplier in this interval therefore has at most $j+1$ digits, proving the bound by induction. Set $b=j+M(j+1)\le2s^{66}$. Since $M b\le 2s^{131}< E/2$, the normalized product
$$
 Q_t=\prod_{v<t}(d_v/E)
$$
is nondecreasing and lies in $[1,2)$ for $t\le M$. Indeed $(1+b/E)^M\le\sum_{\ell=0}^{M}(Mb/E)^\ell<2$ by the binomial theorem.

Let $\theta=u_a/10^{d_0-1}\in[1,10)$. At time $t$ the normalized mantissa before renormalization is $\theta Q_t\in[1,20)$. Hence
$$
 d_t=d_0+jt+e_t,\qquad e_t\in\{0,1\},
$$
where $e_t$ is nondecreasing. There is at most one change of $e_t$. Among the $M+1$ consecutive indices there is a contiguous block with at least $4y+1$ indices on which $e_t$ is constant. Their digit counts form an arithmetic progression of difference $j$ and are all in $[E,2E]$. The three chosen blocks are chronologically disjoint, since $2\cdot10^j<10^{j+1}$ and digit counts are nondecreasing.

### Divisibility contributed by the earlier blocks

For every prime power $w=p^e\le y$, at least one of $k-2,k-1$ is coprime to $w$. In its block, any $w$ successive entries of the progression run through all residues modulo $w$. Therefore at least three different terms in that earlier block are divisible by $w$. From the start of the third block onward the trial value is a multiple of $p^{3e}$: all those earlier digit counts have already been multiplied in. In particular at every index of the third block, the trial value is divisible by the product of any three positive integers at most $y$. To see this, inspect a prime divisor $p$ of that product. If $e$ is the largest exponent of $p$ in one of the three integers, $p^e\le y$ and the total exponent is at most $3e$.

### A three-factor value inside the third progression

Denote the first digit count in the third block by $a$. Its progression contains $a,a+k,\ldots,a+4yk$. Target its center $X=a+2yk$. Because counts throughout the block stay in $[T,2T]$, one has $T\le X\le2T=20s^{144}$. Let $c=ks^{24}+1$. Then $s^{24}\le c\le s^{26}$ and $c\equiv1\bmod k$.

Since $k$ is odd, choose $A$ to be the smallest integer at least $\sqrt{X/c}$ satisfying $2A\equiv a+1\bmod k$. Next choose $B$ to be the smallest integer at least $\sqrt{A^2-X/c}$ satisfying $2B\equiv a-1\bmod k$. Both upward roundings have error less than $k$. Thus
$$
 A\le \sqrt{20}s^{60}+k\le s^{61}, \qquad
 0\le A^2-X/c\le 2Ak\le2s^{62},\qquad
 B\le\sqrt{2}s^{31}+k\le s^{32}.
$$
Put $d=c(A^2-B^2)$. If $v=\sqrt{A^2-X/c}$ then
$$
0\le X-d=c(B-v)(B+v)\le 2ckB\le2s^{59}<y.
$$
Since $X\ge T>y$, this yields $d>0$ and $A>B$. Also $A-B\equiv1\bmod k$, $A+B\equiv a\bmod k$, and hence $d\equiv a\bmod k$. The inequalities $X-y<d\le X$ place $d$ in the third progression. Its three positive factors $c,A-B,A+B$ are at most $y$, because $A+B\le s^{61}+s^{32}\le s^{64}$. At the index where the digit count equals $d$, the trial value is divisible by $d$ by the preceding section. This proves the claim.

### Infinitely many divisions on the original orbit

Let $T$ be the original multiply-or-divide map. Until its first divisible state, its trajectory follows the multiplication-only trajectory term for term. The preceding theorem therefore gives a divisible state on the actual orbit from every positive seed. The division of a positive multiple by its positive digit count yields a positive quotient, so every iterate is positive. Apply the first-division result to $T^L(x)$ for any prescribed $L$. This proves that some $N\ge L$ satisfies $d(T^N(x))\mid T^N(x)$, and hence that the division indices are unbounded.

### References and verification

Bernardo Recamán Santos posed the [eventual-periodicity question](https://mathoverflow.net/questions/412623/is-this-sequence-always-periodical). The companion result for prime seeds gives arbitrarily long initial waits before this first division. The [standalone Lean proof](proofs/mo-412623.R1.H1.lean) proves both the first division and the unboundedness of division indices on the original orbit. Its kernel audit uses only propositional extensionality, classical choice and quotient soundness. The linter recognizes the exact first hypothesis of the submitted reduction. The open second hypothesis asks whether the values seen at division indices are bounded separately on each orbit.
