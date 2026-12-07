# The product of the four nonlinear prime bases

In representations $p=q+a^2+b^3+c^4+d^5$ by primes, let $V(p)$ be the least product $abcd$, with value $+\infty$ if no representation exists. Put
$$
H(x)=\frac{\log x\,\log\log x}{(\log\log\log x)^3}.
$$
All limiting statements below concern sufficiently large positive arguments. For each fixed $t>0$ one has
$$
\limsup_{X\to\infty}\frac{\#\{p\le X:V(p)\le tH(p)\}}{\pi(X)}
\le 64 C_2\mathcal M\,t < 60.31t.
$$
Here $C_2$ and $\mathcal M$ are the twin-prime constant and the mean local correction computed in [the maximum-base theorem](SmallPrimeBases.md). Consequently $V(p)>H(p)/h(p)$ on a density-one set of primes for every specified positive $h\to\infty$. The lower relative density for $V(p)>H(p)/128$ exceeds $52.8\%$. The limit superior of $V(p)/H(p)$ exceeds $0.01658$. The product allows a single large prime base and three small ones, so the earlier maximum-base estimate alone does not give this result.

## Prime tuples under a product constraint

Let $U(Y)$ count ordered quadruples of primes with product at most $Y$, allowing repetition. Then
$$U(Y)\sim 4\frac{Y}{\log Y}(\log\log Y)^3.$$
For a fixed modulus $m$, each prescribed quadruple of reduced residue classes accounts asymptotically for $1/\varphi(m)^4$ of these tuples. Here are elementary proofs of both assertions, using the prime number theorem in fixed progressions and its partial-summation consequence for reciprocal primes.

Set $z=Y^{1/\log\log Y}$. First choose which coordinate is larger than $z$ and let the other three be at most $z$. For their product $v$, the upper endpoint $Y/v$ of the remaining prime is between $Y^{1-o(1)}$ and $Y$. The prime number theorem uniformly estimates its count by $(1+o(1))Y/(v\log Y)$, with an additional factor $1/\varphi(m)$ in a prescribed reduced class. Subtracting primes below $z$ costs at most $O(z^4)$ over all the choices. Summing reciprocals of the three small primes gives $(1+o(1))(\log\log Y)^3$ or the same expression divided by $\varphi(m)^3$ when three reduced classes are prescribed. There are four choices for the largest coordinate.

To bound the rest, products below $\sqrt Y$ contribute $O(\sqrt Y(1+\log Y)^3)$ even with all four coordinates allowed to be positive integers, by summing $\sqrt Y/(abc)$. For products above $\sqrt Y$ a largest prime is at least $Y^{1/8}$. Fix the other three and write $B=Y/v$. For viable choices $\log B\ge(\log Y)/8$ and the prime count is $O(Y/(v\log Y))$. If at least two primes exceed $z$, one of the three reciprocal sums costs only $O(\log\log\log Y)$, by the prime harmonic sum on $(z,Y]$. This gives $o(U(Y))$ relative to the main term already obtained. If all primes are at most $z$ their count is at most $z^4$. These bounds apply equally to restricted residue classes. They also show that the contribution from a coordinate dividing any fixed modulus is negligible, by replacing its reciprocal sum by a constant. [Prime number theorem in arithmetic progressions](https://dlmf.nist.gov/27.12)

## Averaging the singular correction on the product region

Let $S=a^2+b^3+c^4+d^5$ and $J(S)=\prod_{\ell>2,\ell\mid S}(1+1/(\ell-2))$. The mean of $J(S)$ on the product region tends to the same $\mathcal M=\prod_{\ell>2}(1+\rho_\ell/(\ell-2))$ as on boxes. For each fixed cutoff $R$, the preceding uniform distribution and CRT give the finite product up to $R$. Tuples in a nonunit class at a prime up to $R$ have negligible frequency and the truncated factor is bounded.

To control the tail, put $L=(\log Y)/40$. Since $S\le4Y^5$, the log of the product over prime divisors $\ell>L$ is at most $\log(4Y^5)/((L-2)\log L)=o(1)$ uniformly. The entire product through $L$ is $O(L)$ by telescoping over all integers $3\le k\le L$, so tuples with $abcd\le\sqrt Y$ are negligible in the weighted sum as well. For the other tuples choose a largest coordinate $u$, which is at least $Y^{1/8}$. The product of the primes up to $L$ is at most $Y^{1/20}$ for all large $Y$. Expand the product of the local factors up to $L$ over squarefree $k$, with coefficient $w(k)=\prod_{\ell\mid k}(\ell-2)^{-1}$. For fixed other coordinates, $k\mid S$ restricts $u$ to at most $5^{\omega(k)}$ reduced classes modulo $k$ by CRT and the polynomial root bound in each residue field. This holds for whichever of the four coordinates is largest, since their exponents are at most five. Primes $u$ on this range cannot divide $k$.

The Brun–Titchmarsh inequality bounds the count up to $B=Y/v$ in each such class by $O(B/(\varphi(k)\log Y))$, since $k\le Y^{1/20}$ and $B\ge Y^{1/8}$. The implied constant is absolute. Summing $B$ over the other coordinates contributes at most $Y(\sum_{p\le Y}1/p)^3$. Dividing by $U(Y)$ and summing over the four choices of largest coordinate, the difference between truncations at $L$ and $R$ is at most a constant times
$$\sum_{\substack{k\ {\rm odd,\ squarefree}\\ \exists\ell\mid k:\ \ell>R}}\frac{5^{\omega(k)}w(k)}{\varphi(k)}.$$
It tends to zero as $R\to\infty$, since $\prod_{\ell>2}(1+5/((\ell-1)(\ell-2)))$ converges. In particular the means of the truncated products stay bounded, so removing the uniformly $1+o(1)$ large-prime factor also gives an $o(1)$ error in the mean. [Brun–Titchmarsh and Siebert bounds, section 12.1](https://archimede.pages.math.cnrs.fr/tme-emt-wiki/_downloads/7c45357d156132d1bf94ff51ee6d5c75/tme-emt-wiki.pdf#page=68)

## Density of prime targets

Take $Y=tH(X)$, so $U(Y)\sim4t\log X$. As in the box argument, Siebert's uniform estimate for prime pairs with a positive even shift is $16 C_2 J(S)X/(\log X)^2$. Odd shifts admit at most two pairs each. Summing over tuples and dividing by $\pi(X)$ proves the stated upper bound, since $H$ is eventually increasing. Taking $t$ small proves the density-one claim and taking $t$ up to $1/(64C_2\mathcal M)$ proves the limit-superior claim. [Finite enclosure for the constants](LocalMean.py) · [Exact rational comparisons](ProductConstant.py)

[PowerFibers.lean](PowerFibers.lean) checks the generic root bound used when choosing the largest coordinate. The prime tuple counts, tail estimate and density deductions are mathematical arguments above. They concern the sizes in possible representations. The conjecture's explicit cutoff of 109 remains open.
