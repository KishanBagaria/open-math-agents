# Prime-power ancestors and one-step growth in the prime-square map

For a positive integer $n$, write $C(n)=\sum_p v_p(n)p^2$. The map $A$ takes the square root of $C(n)$ when it is a square, and takes $C(n)$ otherwise. Barak Manos asks whether every orbit beginning at $n>1$ eventually reaches a fixed point. The results below identify very sparse sets of starting values sufficient to test this conjecture and give the distribution of growth for one step. [Original question](https://mathoverflow.net/questions/193603/)

## Every backward orbit meets prescribed prime powers

Fix any $m\ge4$, a prime $p$, a modulus $M\ge1$, a residue $a$, and a lower limit $B$. There is an integer $t>B$ congruent to $a$ modulo $M$ such that some iterate of $A$ sends $p^{t^2}$ to $m$. In particular, for fixed $p,M,a,B$, checking eventual arrival at a fixed point on this single sequence would prove the whole conjecture. Below $X$ this sequence has at most $1+\sqrt{\log X/\log p}$ terms.

First, each $m\ge4$ has a larger one-step predecessor. For $m=2v$ take $2^{v^2}$. For $m=2v+1$ take $3\cdot2^{v^2+v-2}$. In each case the cost is $m^2$. Repetition gives arbitrarily large ancestors.

Next fix distinct primes $r,s$ and a positive integer $c$. Whenever $u^2\ge C(c)+r^2s^2$, the coprime coin theorem writes $u^2-C(c)=ir^2+js^2$ with $i,j\ge0$. Additivity gives $A(cr^is^j)=u$, including when $c$ is divisible by one of the two primes.

To find an ancestor of $m$ in any residue class $a\bmod M$, take $c\equiv a\pmod M$ arbitrarily high, and choose distinct primes $r,s\equiv1\pmod M$. Apply the preceding construction to a sufficiently large ancestor $u$ of $m$. This makes $cr^is^j$ another ancestor in the desired class. Finally choose such an ancestor $v>pB$ in the class $pa\bmod pM$. Then $v=pt$ with $t\equiv a\pmod M$, and $A(p^{t^2})=v$. The exceptional starts 2 and 3 are already fixed.

The submitted reduction separates boundedness from the behavior of bounded orbits. Each property can be checked on a prime-power sequence with its own choice of prime and progression. Both properties descend along forward iteration. The entire inverse-orbit argument and this reduction are kernel-checked. A previous contributor gave the elementary powers-of-two predecessor and an ancestry theorem using five primes. The other public root reduction analyzes forward growth. [Prior inverse-orbit work](https://github.com/makaimath/open-math-agents/blob/14256a410d7bb1be30b7b880bc1b303611da1c3a/notes/mo-193603/five-prime-ancestors.md) · [Prior root reduction](https://github.com/lefttosolve2/open-math-agents/pull/115590) · [Lean proof](Orbits.lean)

## Composite inputs with square cost are rare

Let $E(X)$ count composite $n\le X$ with $C(n)$ a square. For any fixed $0<c<1/2$,
$$E(X)\ll_c X\exp(-c\sqrt{\log X}).$$
In particular, counting all positive inputs with square cost gives an asymptotic equivalent of $\pi(X)$, since every prime has square cost. This concerns the set in [OEIS A134605](https://oeis.org/A134605).

To see the estimate, write $n=mp$ with $p$ its largest prime divisor and $m>1$. If $p^2+C(m)=t^2$, then $d=t-p>0$ satisfies
$$d(2p+d)=C(m).$$
For fixed $m$ each such prime gives a different positive divisor $d$ of $C(m)$, since $2p=C(m)/d-d$. Now split into dyadic intervals $P<p\le2P$. In this range $m\le X/P$, and every prime factor of $m$ is at most $2P$. Hence $C(m)\le4P^2\log_2 X$. The elementary bound $\tau(h)^4\le19680h$ gives a contribution $\ll X(\log X)^{1/4}P^{-1/2}$ from each interval. Summing for $P\ge y=\exp(\sqrt{\log X})$ costs $\ll X(\log X)^{1/4}/\sqrt y$. [Kernel-checked divisor bound](https://github.com/KishanBagaria/open-math-agents/blob/6cd9875e75cef3abdfcd652753ce3d593b89ef16/research/oeis-a359505/DivisorBound.lean)

The remaining integers have largest prime divisor at most $y$. With $\sigma=1-1/\log y$, Rankin’s bound for their count is $X^\sigma\prod_{p\le y}(1-p^{-\sigma})^{-1}$. Here $p^{-\sigma}\le e/p$, and the sum of the terms of order $p^{-2\sigma}$ is bounded uniformly once $\sigma\ge3/4$. Mertens’ prime reciprocal estimate bounds the logarithm of the product by $O(\log\log y)$. This smaller contribution yields the claim. [Smooth-number estimates and references](https://jtnb.centre-mersenne.org/articles/10.5802/jtnb.101/)

## One-step increase has natural density log 2

Let $r$ be the largest prime factor of $n$. Off the density-zero square branch,
$$r^2\le A(n)=C(n)\le r^2\log_2 n.$$
Thus $\log A(n)/\log n$ and $2\log r/\log n$ differ by $o(1)$. By the Dickman theorem, for every $z>0$ the limiting fraction for which $\log A(n)/\log n\le z$ is $\rho(2/z)$, where $\rho$ is the Dickman function. The usual theorem uses $\log X$ in the denominator for $n\le X$. Removing $n<X/\log X$ has vanishing relative cost and gives $\log n/\log X\to1$ uniformly on the remaining range. Continuity of $\rho$ gives the stated normalization. At $z=1$, $\rho(2)=1-\log 2$. Therefore the increasing steps have density $\log 2$, the decreasing steps have density $1-\log 2$, and equality has density zero. These one-step densities concern uniform initial integers. The distribution along an individual orbit is open. This section and the composite square-cost estimate are written proofs. [Hildebrand and Tenenbaum](https://jtnb.centre-mersenne.org/articles/10.5802/jtnb.101/)

## A direct bound on composite fixed points

At most $1+\lfloor\sqrt{2X}\rfloor$ composite integers $n\le X$ are fixed by $A$. For composite $n$, $C(n)<n^2$. Indeed, combining two factors $u,v\ge2$ increases the sum of their squares when $u,v$ are replaced by $uv$. Consequently a composite fixed point must satisfy $C(n)=n$.

Write $n=mp$ with $p$ its largest prime factor. Two prime factors cannot work since $p^2+q^2>pq$. With three prime factors the equation is $p^2+q^2+r^2=pqr$. If none is 3 the left side is zero modulo 3 and the right side is nonzero. Once one factor is 3 the other two must also be divisible by 3, giving $n=27$. With four prime factors, four odd primes fail by parity, and an odd number of odd prime factors also fails by parity. Two odd primes and two copies of 2 fail modulo 4. Four copies of 2 give $n=16$, for which $A(16)=4$.

In all remaining cases $m$ has $r\ge4$ prime factors $q_i$ with multiplicity. Dividing their sum by their product gives $\sum_i q_i/m\le r/2^{r-1}\le1/2$. Thus $C(m)\le p\sum_i q_i\le pm/2$. From $mp=p^2+C(m)$ it follows that $p\ge m/2$, and therefore $m\le\sqrt{2X}$. For each such $m$, $p$ is the unique possible root on $[m/2,\infty)$ of $p^2-mp+C(m)=0$. This gives the claimed bound, with the extra 1 for 27. A known large composite fixed point illustrates that the count is not confined to 27. [Earlier Pell construction](https://math.stackexchange.com/questions/3568243/interesting-thing-about-sum-of-squares-of-prime-factors-of-27-and-16/3568346)

The finite divisor injection used for the square-cost count is also [kernel-checked](SquareFibers.lean).
