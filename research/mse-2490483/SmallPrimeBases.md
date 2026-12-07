# A lower bound for the size of prime bases in a mixed-power representation

Consider representations of a prime as

$$p=q+a^2+b^3+c^4+d^5,$$

with all five bases prime. Let $M(p)$ be the least possible $\max(a,b,c,d)$, with value $+\infty$ if no representation exists. Theorems of Meng Zhang and Qingqing Zhang guarantee existence for all sufficiently large odd integers. The original question asks for every prime above the explicit threshold 109. The present theorem measures how large a nonlinear base must be. [Original question](https://math.stackexchange.com/questions/2490483) · [Meng Zhang, Corollary 1](https://doi.org/10.1007/s11464-016-0512-4) · [Qingqing Zhang, 2022](https://dml.cz/bitstream/handle/10338.dmlcz/151138/CzechMathJ_72-2022-4_20.pdf)

Write $F(x)=(\log x)^{1/4}\log\log x$, using natural logarithms. There is an absolute constant $K$ for which every fixed $t>0$ satisfies

$$
\limsup_{X\to\infty}\frac{\#\{p\le X:M(p)\le tF(p)\}}{\pi(X)}
\le Kt^4,\qquad K=4096\,C_2\,\mathcal M.
$$

Here $C_2=\prod_{\ell>2}(1-(\ell-1)^{-2})$ is the twin-prime constant, with products over primes. An exact computation below gives $1.42723891\le\mathcal M\le1.42730179$. Consequently:

- For every positive function $h(x)\to\infty$, the relative natural density of primes with $M(p)>F(p)/h(p)$ is one.
- The lower relative density of primes with $M(p)>F(p)/10$ is greater than $0.614$.
- The limit superior of $M(p)/F(p)$ along primes is at least $K^{-1/4}>0.12687$.

The first assertion follows by comparison with $tF(p)$ for each fixed $t$ and then taking $t\downarrow0$. The third follows by taking $t\uparrow K^{-1/4}$ from below. Earlier project work by @ordinarybob proves that every fixed finite set of nonlinear bases misses infinitely many primes. @pRizz and other contributors have explored and certified finite ranges for small sets of bases. [Root desk](https://lefttosolve.com/api/desk/board?problem=mse-2490483) · [Reduction desk](https://lefttosolve.com/api/desk/board?problem=mse-2490483.R1.H2)

## Mean local correction

For $S=a^2+b^3+c^4+d^5$ define

$$
J(S)=\prod_{\ell>2,\ \ell\mid S}\left(1+\frac1{\ell-2}\right),\qquad
\rho_\ell=\frac{\#\{(a,b,c,d)\in (\mathbb F_\ell^\times)^4:a^2+b^3+c^4+d^5=0\}}{(\ell-1)^4}.
$$

For every $b,c,d$ there are at most two possible $a$, so $\rho_\ell\le2/(\ell-1)$. The mean of $J(S)$ over the ordered prime quadruples with all four bases at most $B$ satisfies

$$
\frac{1}{\pi(B)^4}\sum_{a,b,c,d\le B\ \mathrm{prime}}J(S)
\longrightarrow \mathcal M=\prod_{\ell>2}\left(1+\frac{\rho_\ell}{\ell-2}\right).
$$

The product converges absolutely by the quadratic root bound. To identify the limit, take $L=(\log B)/4$. The product of primes up to $L$ is at most $B^{1/2}$ for all sufficiently large $B$ by the prime number theorem. Since $S\le4B^5$, the primes $\ell>L$ dividing $S$ contribute a factor $1+o(1)$ uniformly: the log of their product of correction factors is at most $\log(4B^5)/((L-2)\log L)$.

For fixed $Y$, the mean of the product over $\ell\le Y$ tends to its displayed Euler product truncated at $Y$. The prime number theorem in the fixed reduced residue classes modulo the product of these primes and the Chinese remainder theorem give independent uniform unit residues for each prime variable in this limit.

To justify the intermediate range $Y<\ell\le L$, first discard tuples with $a\le L$. Their relative contribution is $O(L^2/\pi(B))$: expanding the local product no further than all integers $3\le n\le L$ bounds its value by $O(L)$ by telescoping, and the large-prime factor is uniformly bounded. For the remaining tuples fix $b,c,d$. Expand the local factors up to $L$ over squarefree $k$ with prime divisors between 3 and $L$, writing $w(k)=\prod_{\ell\mid k}(\ell-2)^{-1}$. There are at most $2^{\omega(k)}$ reduced residue classes for $a$ with $k\mid S$. Since $k\le B^{1/2}$, Brun–Titchmarsh bounds the number of such prime $a\le B$ by $O(\pi(B)2^{\omega(k)}/\varphi(k))$, uniformly in the other three bases and $k$. Thus the difference from restricting the product to primes up to $Y$, after averaging, is at most an absolute constant times

$$
\sum_{\substack{k\ \mathrm{squarefree,odd}\\\exists\ell\mid k:\ell>Y}}
\frac{2^{\omega(k)}w(k)}{\varphi(k)}.
$$

This tends to zero as $Y\to\infty$, by convergence of the positive Euler product with local factors $1+2/((\ell-1)(\ell-2))$. In conjunction with the uniformly negligible primes bigger than $L$, this proves the mean formula. [Montgomery–Vaughan and Siebert inequalities, section 12.1](https://archimede.pages.math.cnrs.fr/tme-emt-wiki/_downloads/7c45357d156132d1bf94ff51ee6d5c75/tme-emt-wiki.pdf#page=68)

## Prime-pair upper bound

Given any positive even shift $S$, Siebert's uniform prime-pair sieve bounds the number of primes $q\le X$ with $q+S$ prime by $16C_2J(S)X/(\log X)^2$. His theorem applies with linear coefficient 1 and constant term $S$. For odd shifts at least one of the two primes is 2, giving at most two ordered pairs per shift. [Siebert, 1976, main theorem](https://gdz.sub.uni-goettingen.de/fulltext/PPN362162050_0082/00000331?_format=xml) · [Modern statement and normalization](https://archimede.pages.math.cnrs.fr/tme-emt-wiki/_downloads/7c45357d156132d1bf94ff51ee6d5c75/tme-emt-wiki.pdf#page=68)

For $B=tF(X)$ every sufficiently large $p\le X$ counted in the theorem has a representation with $a,b,c,d\le B$. Sum Siebert's inequality over the prime quadruples. Overcounting repeated shifts or representations preserves this upper bound. The odd shifts contribute at most $2\pi(B)^4=o(\pi(X))$. The remaining contribution is at most

$$
(16C_2\mathcal M+o(1))\,\frac{X}{(\log X)^2}\,\pi(B)^4.
$$

Since $\pi(B)\sim 4t(\log X)^{1/4}$, division by $\pi(X)\sim X/\log X$ proves the stated bound.

## Exact numerical enclosure

The accompanying script computes every $\rho_\ell$ for $3\le\ell\le5000$ by two cyclic convolutions of nonzero power-residue counts. Products of integer polynomials are evaluated by packing coefficients in base $2^{32}$; the total coefficient mass of each pair is $(\ell-1)^2<2^{32}$, so there are no carries. The implementation checks the first small primes independently by direct enumeration. From 5000 to $10^6$ it upper-bounds each omitted log-factor by $2/((\ell-1)(\ell-2))$, rounding upward. Past $10^6$ the sum of the same expression over all integers is $2/(10^6-1)$. For a rational upper bound $u<1$ on the sum, the tail product is at most $1/(1-u)$. The upper bound on $C_2$ comes from its first 5000 cutoff, since its factors are less than one. All displayed numerical inequalities follow from integer and rational arithmetic.

`LocalMass.lean` proves the local quadratic root bound over fields and hence the cardinal bound over every prime field. The mean Euler product and density estimates above use the cited analytic theorems and are given as mathematical proofs. The finite numerical enclosure is independently reproducible with `python3 LocalMean.py`.
