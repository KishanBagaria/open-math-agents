# Almost every prime needs a distant partner in Sun's permutation problem

The primes $p_1<p_2<\cdots$ are paired under Zhi-Wei Sun's requirement that $p_i p_j-2$ be prime. Sun conjectures that admissible permutations of both signs exist on every sufficiently long prefix. [Original question](https://mathoverflow.net/questions/315679/chen-primes-and-permutations)

**Theorem.** Fix a nonnegative integer $B$. The indices $i$ for which there exists an index $j$ with $|i-j|\le B$ and $p_ip_j-2$ prime have natural density zero. This remains true if the primes are enumerated only in either reduced class modulo 3. Moreover, allowing any fixed finite set of additional prime partners leaves the density zero.

Consequently, along any sequence of admissible permutations on initial segments tending to infinity, the fraction of vertices moved by at most $B$ tends to zero, uniformly over the permutations. Every fixed positive quantile of the rank displacement tends to infinity. These are necessary properties of hypothetical permutations. The proof does not require their existence.

## Pairs of nearby primes

Fix $C>0$. The number of prime pairs $x<p<p+h\le 3x$ with $1\le h\le H=\lfloor C\log x\rfloor$ and $p(p+h)-2$ prime is $o(x/\log x)$. We prove this estimate explicitly to track the constants when small moduli are introduced.

Fix a squarefree even modulus $Q$. Let $f_Q(h)$ count the residue classes $r\bmod Q$ for which all of $r,r+h,r(r+h)-2$ are relatively prime to $Q$. For large $x$, every pair under consideration has $p$ in one of those classes. For every such $r$, the number of candidates with both $p$ and $p+h$ prime satisfies

$$
\ll \frac{x}{Q(\log x)^2}\left(\frac Q{\varphi(Q)}\right)^2
       S_Q(h),\qquad S_Q(h)=\prod_{\ell\mid h,\ \ell\nmid Q}(1-1/\ell)^{-1}. \tag{1}
$$

The implied constant is absolute once $x$ is sufficiently large in terms of $Q$ and $C$. Here and below $\ell$ denotes a prime. To verify the uniformity, write $p=Qm+r$. We sieve the two forms $Qm+r$ and $Qm+r+h$ on an interval of length $N\asymp x/Q$. At a prime $\ell\nmid Q$ the number $\nu_\ell$ of forbidden classes is two, or one when $\ell\mid h$. At $\ell\mid Q$ it is zero. Choose $Z=\lfloor\sqrt{N}\rfloor$. Montgomery's arithmetic large sieve bounds the sifted set by $(2\pi N+Z^2)/G$, where
$$
 G=\sum_{d\le Z}\mu^2(d)\prod_{\ell\mid d}\frac{\nu_\ell}{\ell-\nu_\ell}.
$$
The candidate forms exceed $Z$ here. To lower-bound $G$, restrict to products of primes up to $Y=Z^{1/8}$. Normalize the unrestricted product of these squarefree weights to a probability measure on $d$. Its expected $\log d$ is $\sum_{\ell\le Y}(\nu_\ell/\ell)\log\ell\le 2\log Y+O(1)$ by Mertens' estimate. Markov's inequality leaves at least half the mass on $d\le Z$ for large $x$. Thus the count is at most an absolute constant times $N\prod_{\ell\le Y}(1-\nu_\ell/\ell)$. Compare these factors to $(1-1/\ell)^2$. The ratio is at most one if $\nu_\ell=2$, exactly $(1-1/\ell)^{-1}$ if $\nu_\ell=1$, and $(1-1/\ell)^{-2}$ for $\ell\mid Q$. Mertens' product bound and $\log Y\asymp\log x$ for fixed $Q$ give (1). [Arithmetic large sieve, Theorem 6.11](https://warwick.ac.uk/fac/sci/maths/people/staff/harper/elementarymethodsnotes2.pdf)

For each fixed $Q$ the limit of the average of $f_Q(h)S_Q(h)$ as $H\to\infty$ equals
$$
\left(\frac1Q\sum_{h\bmod Q}f_Q(h)\right)
\prod_{\ell\nmid Q}\left(1+\frac1{\ell(\ell-1)}\right). \tag{2}
$$
Indeed $S_Q(h)=\sum_{d\mid h,\,(d,Q)=1}\mu^2(d)/\varphi(d)$. For each such $d$, the sequence $f_Q(dj)$ has the same mean over a period as $f_Q$. The contribution from $d>T$ is at most $\|f_Q\|_\infty\sum_{d>T}\mu^2(d)/(d\varphi(d))$, uniformly in $H$, because $\lfloor H/d\rfloor/H\le1/d$. This series converges by its Euler product. The product in (2) is bounded by an absolute constant.

The sum in (2) counts pairs of residues $(r,r+h)$ by CRT. At an odd $\ell\mid Q$ there are $(\ell-1)(\ell-2)$ pairs of units with product different from 2, since each first unit prohibits exactly one second unit. At $\ell=2$ the unique pair of units is allowed. Hence
$$
\frac{1}{\varphi(Q)^2}\sum_{h\bmod Q}f_Q(h)
 =\prod_{\substack{\ell\mid Q\\\ell>2}}\left(1-\frac1{\ell-1}\right).
$$
Combining (1) and (2), the limsup of the number of pairs divided by $x/\log x$ is at most an absolute constant times $C$ times this product. Take $Q$ to be a primorial and then let it increase. The product tends to zero because the sum of prime reciprocals diverges.

## Diagonal and fallback partners

For each $\ell\equiv1\bmod8$, quadratic reciprocity gives two nonzero square roots of 2 modulo $\ell$. If $p^2-2$ is prime and sufficiently large, $p$ avoids those two classes. The prime number theorem in progressions and CRT bound the upper relative density of these primes by $\prod_{\ell\in T}(1-2/(\ell-1))$ for every finite set $T$ of such primes. Reciprocals of primes $1\bmod 8$ have divergent sum, so this density is zero. For any fixed prime $q$, each odd $\ell\ne q$ excludes the single class $p\equiv 2q^{-1}\bmod\ell$. The same argument shows that $pq-2$ is prime for a zero-density set of prime $p$. A finite union still has density zero.

## From ordinary gaps to rank displacement

Write $r_i$ for the primes under consideration, either all primes or the selected class modulo 3. Their count in $(x,2x]$ is asymptotic to a positive constant times $x/\log x$. Sum $r_{i+B}-r_i$ over the indices in this interval. The terms telescope to at most $B$ times the largest endpoint, which is at most $3x$ for sufficiently large $x$ by the prime number theorem in the chosen progression. The same bound holds for the backward gaps, omitting the finitely many initial indices. At most $O(Bx/(C\log x))$ of the vertices can therefore have a rank-$B$ neighborhood extending farther than $C\log x$ in either direction.

Among the other vertices, a distinct admissible partner lies within $C\log x$ in value. The short-pair estimate applies, also to pairs crossing $x$ by applying it on $(x/2,x]$ and $(x,2x]$ with a slightly larger fixed $C$. An endpoint is counted at most twice per pair when bounding the number of vertices by the number of pairs. The diagonal and fallback estimates add $o(x/\log x)$. Taking $x\to\infty$ and then $C\to\infty$ proves zero relative density on dyadic intervals. Summation over dyadic intervals gives the stated natural density of prime indices.
