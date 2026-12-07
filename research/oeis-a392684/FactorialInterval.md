# A factorial interval for Sun’s LCM partitions

Let $F=k!$ and let $w_p=p^{v_p(F)}$ for each prime $p\le k$. Write $s=\pi(k)$. For every $k\ge7$, every integer in the closed interval

$$
\left[k-s+\sum_{p\le k} w_p,\quad \lfloor e k!\rfloor-1\right]
$$

is a sum of exactly $k$ positive divisors of $F$ whose least common multiple equals $F$. Yizhi Jiao’s prior reduction proves that the lower endpoint is the smallest feasible total, even when the consecutive factors specifying the LCM may start anywhere. It also proves the lower endpoint is at most $2^k-2$. The interval therefore covers Sun’s conjecture from its proposed threshold up to the stated upper endpoint. [Sun’s question](https://mathoverflow.net/questions/507228/) · [OEIS A392684](https://oeis.org/A392684) · [Jiao’s formal result](https://github.com/lefttosolve2/open-math-agents/pull/130710)

## An exact number of divisors

Let $D(k,j)=k!/(k-j)!$ for $j\le k$, and let $U(k,m)=\sum_{j=1}^m D(k,j)$. For $1\le m\le k$, every integer in $[m,U(k,m)]$ is the sum of exactly $m$ positive divisors of $k!$.

First, every integer between $m$ and $km$ is a sum of $m$ integers in $[1,k]$. These all divide $k!$. For a larger total $R$, take $d=1+((R-1)\bmod k)$ and $q=(R-d)/k$. Then $q\ge m-1$. The identity $U(k,m)=k(1+U(k-1,m-1))$ gives $q\le U(k-1,m-1)$. As $R>km$, this case has $m\ge2$. Apply induction to $q$, multiply every divisor of $(k-1)!$ obtained there by $k$, and adjoin $d$.

Suppose $a_1,\ldots,a_s$ divide $F$ and have LCM $F$, with $s<k$ and sum $S$. They give every total from $S+k-s$ through $S+U(k,k-s)$. In particular, their interval reaches $S+F/s!$.

## Overlap while merging prime powers

Initially the anchors are the $w_p$, whose product and LCM are $F$. Every $w_p\ge\lceil k/2\rceil$. Indeed, $a=\lfloor k/p\rfloor\ge1$, $p^a\mid k!$, and $p^a\ge pa>k/2$. Also $w_2,w_3\ge k$ for $k\ge7$, by $2^a\ge2a+1$ for $a\ge3$ and $3^a\ge3a+2$ for $a\ge2$. There are at most $\lceil k/2\rceil$ anchors, by counting the odd primes and 2.

Keep $A=w_2$ untouched, and start an accumulator $C=w_3$. At a step with $s\ge3$ anchors, multiply $C$ by another anchor $t$. The product of the $s-2$ untouched factors is at least $s!$. It includes $A\ge6=3!$, and each of the other $s-3$ factors is at least $s$, enough for each successive multiplier $4,\ldots,s$. Thus $Ct\le F/s!$. The old interval ends at least at $S+F/s!$. The new interval starts at $S-C-t+Ct+k-s+1$, which is at most the old endpoint since $C\ge k$. All new anchors divide $F$ and jointly enforce the old LCM.

The terminal two anchors $A,C$ satisfy $AC=F$, $A,C\ge k$, and $2\mid A$. Their interval extends to $A+C+F/2$. Replace $C$ by $F/2$. Since $C\mid F/2$, the LCM stays $F$. The lower endpoint of the new interval is $A+F/2+k-2$, and its upper endpoint is at least $A+F$. This reaches the start $F+k-1$ of the interval with the sole anchor $F$.

That final interval ends at $F+U(k,k-1)=F\sum_{j=0}^{k-1}1/j!$. Its integer value is $\lfloor eF\rfloor-1$, since the omitted $j=k$ term is 1 and all later terms have positive sum bounded by $\sum_{r\ge1}(k+1)^{-r}=1/k<1$. Lean uses the finite integer sum for this endpoint.

## What remains

The official reduction preserves the ancestor’s exclusion of totals already reached by its arithmetic progressions. It splits the remaining cases at $k\,k!$. Above this point a solution must use a block starting at 2 or later, since each divisor of $k!$ is at most $k!$. Between the factorial-radix endpoint and $k\,k!$, the first block may still give some totals.

Earlier work obtained an uninterrupted interval of length $2^t$ just above the minimum and established full coverage for each $k\le7$. A separate construction proved the window $2^k-2\le n<2^{k+1}$ for $k\ge65$. The proof here uses their prime-power starting idea and a different exact-length representation and factor-merging argument. [Jiao’s reduction](https://github.com/lefttosolve2/open-math-agents/pull/130710) · [Large-k endpoint proof](https://github.com/balacccpbule-ux/left-to-solve-research/blob/9eccc4cd404a03996790add3217d6e192abac120/proofs/oeis-a392684.R1.H1.lean)
