# An explicit large-prime range for Brennan’s squarefree witnesses

For every prime $p\ge 2^{160}$, more than $p/32$ ordered pairs of integers $2\le a,b<p$ satisfy $ab\equiv1\pmod p$ and have squarefree product. Each product is a nontrivial squarefree integer below $p^2$, and all its prime factors are below $p$. The count is of ordered factorizations. Several can give the same witness.

This gives a numerical upper endpoint for the finite range left by the arithmetic step of A359505. Munsch and Shparlinski already obtained much smaller smooth squarefree representatives asymptotically, and their section 5.3 gives nontrivial representatives. The project’s earlier research used their result and checked inverse pairs computationally through one hundred million. The argument here supplies an explicit cutoff and a lower bound for the number of useful ordered pairs. [Munsch and Shparlinski](https://arxiv.org/pdf/1710.04705) · [Prior project work](https://lefttosolve.com/api/desk/board?problem=oeis-a359505)

## Counting small obstructions

The inverse graph consists of pairs $1\le a,b<p$ with $ab\equiv1\pmod p$. If $A,B$ are arithmetic progressions of nonzero step modulo $p$, the number of graph points in $A\times B$ differs from $(p-1)|A||B|/p^2$ by at most
$$E=2\sqrt p\,(2+\log p)^2.$$
Indeed use additive Fourier expansion on the two coordinates. The zero-frequency pair gives the stated main term. At every other frequency pair the complete Kloosterman sum has absolute value at most $2\sqrt p$, including the cases with one zero frequency. The normalized sum of absolute Fourier coefficients of either progression is at most $2+\log p$. Multiplication by its nonzero step permutes the frequencies. For an interval, pairing frequencies $j$ and $p-j$ and using the geometric-series bound $p/(2j)$ for $1\le j\le(p-1)/2$ gives the claimed harmonic-sum bound. [Elkies, Kloosterman sums](https://people.math.harvard.edu/~elkies/M229.19/kloos.pdf)

First forbid $4\mid ab$ and $9\mid ab$. For a prime $q$, the proportion of pairs of residues modulo $q^2$ for which $q^2\nmid ab$ is $(1-1/q)^2(1+2/q)$. CRT therefore gives exactly $480$ good pairs of residue classes modulo $36$, a proportion of $10/27$. Each class in $[1,p-1]$ has at least $p/36-2$ elements. Its pair's main term is at least $p/1296-1$. Thus at least $10p/27-480(E+1)$ graph points survive.

Write $R=p^{2/5}/16$ and $V=p^{2/3}$. For all primes $q\ge5$, at most $2p/q^2$ pairs have $q^2\mid a$ or $q^2\mid b$, since each coordinate determines the other. For each prime $5\le q\le R$, the number with $q\mid a,b$ is at most $p/q^2+E$ by the progression estimate. The sum of $1/q^2$ over primes $q\ge5$ is less than $1/10$. To verify this without a prime sum, include all $6k\pm1$, $k\ge1$, sum the first three terms of each series exactly, and bound the two tails by the integrals $1/(6\cdot17)+1/(6\cdot19)$. The resulting rational number is less than $1/10$.

Discard the point $(1,1)$. The remaining candidate pairs have squarefree coordinates and no shared prime $q\le R$. Their number is at least
$$ (10/27-3/10)p - (480+R)E-481.$$

## Bounding large shared primes

For $R<q\le V$ prime, write $a=qi$, $b=qj$, and $ab=1+kp$. Then $0\le k<p$ and $k$ lies in one class modulo $q^2$. Thus at most $p/q^2+1$ such $k$ arise. For each $k$, the ordered factorizations of $ij=(1+kp)/q^2<(p/q)^2$ number at most $12\sqrt{p/q}$. To see this, for every $n\ge1$ the divisor count satisfies $\tau(n)^4\le19680n$. On a prime power $l^e$, bound $(e+1)^4/l^e$ respectively by $41,10,4,3,2,2$ at $l=2,3,5,7,11,13$, and by one for $l\ge17$. The six finite maxima follow by checking $e\le5$, since $(e+2)^4\le2(e+1)^4$ for $e\ge5$. Multiplication gives the claimed constant, below $12^4$. [Lean proof](DivisorBound.lean)

Summing over all integers in place of the primes gives at most
$$12p^{3/2}\frac{2}{3}(R-1)^{-3/2}+24\sqrt{pV}
\;\le\;528p^{9/10}+24p^{5/6}.$$
Here $R\ge100$, so $(R/(R-1))^{3/2}<33/32$, and $16^{3/2}=64$. For $q>V$, we have $i,j<p^{1/3}$. For fixed $i,j$ the congruence $q^2ij\equiv1\pmod p$ has at most two roots modulo $p$. This contributes at most $2p^{2/3}$ more ordered pairs. The stronger Lean lemma in [Sharp.lean](Sharp.lean) counts each pair of reduced coprime cofactors at most once, but the two-root estimate suffices here.

For the medium-prime estimate in the submitted Lean reduction, put $T=\lfloor\lfloor\sqrt{p}\rfloor/128\rfloor$. Then $T\ge\sqrt p/128-2\ge p^{1/3}$ throughout this range, since $p^{1/6}\ge 2^{26}$. Hence $qT<p$ implies $q<V$, and the medium-prime estimate above covers the hypothesis. For $qT\ge p$, the submitted Lean file proves the bound $2T^2$ directly. The medium estimate is also fully formalized. Its independent integer proof bounds each cofactor product’s divisor count by $50H^3$, with $H=\lfloor p^{1/10}\rfloor$, and sums over odd candidate divisors using $4\lfloor p/(2u+1)^2\rfloor+\lfloor p/(u+1)\rfloor\le\lfloor p/u\rfloor$. [Standalone Lean proof](MediumBound.lean)

## Checking the constants

Let $t=\log_2 p\ge160$. After division by $p$, the error in the lower bound for candidates, and the error from the large shared primes, respectively are at most
$$960(2+0.7t)^2 2^{-t/2}+481\,2^{-t}+
\tfrac18(2+0.7t)^2 2^{-t/10}$$
and
$$528\,2^{-t/10}+24\,2^{-t/6}+2\,2^{-t/3}.$$
Every term decreases for $t\ge160$. For the slowest polynomial-exponential term, the logarithmic derivative is $1.4/(2+0.7t)-(\log 2)/10<0$. At $t=160$ the first display is less than $0.025$ and the second less than $0.0081$. In particular the number of candidates exceeds $p/24$ and the number with a large common prime is less than $p/100$. Subtracting the two sharper errors leaves a proportion greater than $10/27-3/10-0.025-0.0081>1/32$.

Independent computations now verify every prime in the original finite search range and extend it through one billion. The open interval between the computations and the analytic proof is $10^9<p<2^{160}$. The upstream Lean finite certificate covers $p\le65536$. [Enumeration and independent verifier](enumeration/README.md)

## Density in every nonzero residue class

Let $S(p,h)$ count the ordered pairs $2\le a,b<p$ such that $ab\equiv h\pmod p$ and $ab$ is squarefree. Uniformly in $1\le h<p$ one has
$$ S(p,h)=p\prod_{q\ {\rm prime}}(1-3/q^2+2/q^3)+O(p/\log p). $$
Moreover $S(p,h)>p/32$ for every such $h$ when $p\ge 2^{160}$.

For the explicit estimate, the graph $b=h/a$ is still a permutation of the nonzero residues. The complete Kloosterman bound used above is uniform in $h$. The medium-prime argument now counts $ab=h+kp$. Since $ab>0$ and $1\le h<p$, we still have $0\le k<p$, and the congruence $q^2\mid h+kp$ singles out one residue class of $k$. The large-prime argument uses at most two roots of $q^2ij\equiv h\pmod p$. Removing points with either coordinate equal to one costs at most two points, increasing the constant 481 to 482. The same numerical margins give $S(p,h)>p/32$.

For the density, put $y=(\log p)/64$ and $W=\prod_{q\le y}q^2$. For sufficiently large $p$, $\log W\le 4y$ by the prime number theorem. Impose $q^2\nmid ab$ for all $q\le y$. The proportion of allowed residue pairs modulo $W$ equals $C_y=\prod_{q\le y}(1-3/q^2+2/q^3)$ by the prime-power count above and CRT. Each coordinate class has $p/W+O(1)$ elements. Summing the rectangle estimate over at most $W^2$ class pairs gives $C_y p+O(W^2(E+1))$ points. Since $W^2\le p^{1/8}$, this error is $o(p/\log p)$.

The remaining bad pairs have either a coordinate divisible by $q^2$ for some $q>y$, or a common prime $q>y$. Coordinate squares cost at most $2p\sum_{n>y}n^{-2}=O(p/y)$. For $y<q\le R$ common primes cost $O(p/y+RE)$ by the progression estimate. For $q>R$ the preceding medium- and large-prime bounds give $O(p^{9/10}+p^{5/6}+p^{2/3})$. Finally $0\le C_y-\prod_q(1-3/q^2+2/q^3)\le3\sum_{n>y}n^{-2}=O(1/y)$. Combining the estimates proves the uniform formula. This proof and the explicit numerical cutoff use classical Kloosterman bounds. They are written arguments. The companion Lean files identify the estimates checked in the kernel.
