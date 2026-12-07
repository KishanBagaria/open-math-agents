# Distinct prime factors at bounded prime-index distance

The restriction on prime partners in the [displacement theorem](Displacement.md) extends to every fixed number of distinct prime factors. Let $r_i$ enumerate all primes or the primes in either reduced class modulo 3. Write $\omega(n)$ for the number of distinct prime divisors of $n$. For fixed nonnegative integers $B,K$ and a fixed finite set of primes $F$, the proportion among $i\le N$ for which
$$
\min_{q\in F\ \cup\ \{r_j:|j-i|\le B\}} \omega(r_iq-2) \le K
$$
tends to zero as $N\to\infty$. In particular it holds simultaneously for all partners in the prescribed window, including the starting prime itself.

For example, fix a block length $L$. At a density-one set of starting indices, **every** product of any two primes in the following $L$ consecutive primes, minus 2, has more than $K$ distinct prime factors. This includes the diagonal. Indeed, apply the theorem with displacement $L$ and exclude the union of the $L$ translates of its density-zero exceptional set. The same blocks simultaneously avoid all fixed fallback partners.

## Distinct primes in a short interval

For a squarefree even modulus $Q$, redefine $f_Q(h)$ in the displacement proof to count all unit pairs $(r,r+h)$ modulo $Q$ for which at most $K$ odd primes dividing $Q$ divide $r(r+h)-2$. A candidate having at most $K$ prime factors must lie in these residue classes. The same arithmetic large-sieve bound (1) and periodic averaging formula (2) apply to this nonnegative periodic function. After normalization by $\varphi(Q)^2$, its sum over one period is exactly the probability that a uniform ordered pair $(U,V)$ of units modulo $Q$ passes the test.

By CRT the local pairs are independent. At each odd $\ell\mid Q$ the probability of $UV=2\bmod\ell$ equals $1/(\ell-1)$: fixing $U$ selects a unique $V$. Thus the number $Y$ of locally detected divisors has mean
$$
m_Q=\sum_{\substack{\ell\mid Q\\\ell>2}}\frac{1}{\ell-1}
$$
and variance at most $m_Q$. Whenever $m_Q>K$, Chebyshev's inequality gives
$$
\Pr(Y\le K)\le\frac{m_Q}{(m_Q-K)^2}.
$$
For primorial $Q$ this tends to zero. The absolute constant in (1) is independent of $Q$ and the extra Euler product in (2) is bounded independently of $Q$. Taking $x\to\infty$ for fixed $C,Q$ and then $Q\to\infty$ proves the same $o(x/\log x)$ estimate for close pairs even when up to $K$ distinct prime factors are allowed.

## Diagonal and fixed partners

For the diagonal, choose a finite set $T$ of primes $\ell\equiv1\bmod8$, excluding 3. By PNT in arithmetic progressions, relative frequencies of the finitely many residue conditions on a prime $p$ agree in the limit with their uniform frequencies among units modulo $\prod_{\ell\in T}\ell$. This also holds with $p$ restricted to a reduced class modulo 3 because all these auxiliary primes are coprime to 3. For each $\ell$ the event $\ell\mid p^2-2$ has probability $2/(\ell-1)$ by quadratic reciprocity, and these events are independent under CRT. Their mean diverges as $T$ exhausts the progression $1\bmod8$, by the divergent reciprocal prime sum in that progression. The same Chebyshev argument shows that $\omega(p^2-2)\le K$ has relative prime density zero.

For a fixed prime $q$, run the same argument at odd $\ell\ne q,3$; exactly one residue is prohibited by $pq=2\bmod\ell$. The divergent mean is now $\sum 1/(\ell-1)$. Take the finite union over $q\in F$.

The rank-to-value telescoping argument in the displacement proof applies without alteration. It bounds vertices meeting the excluded wide-gap case by $O(Bx/(C\log x))$, after which $C\to\infty$ proves the assertion.

This density theorem and its analytic inputs are established in the mathematical manuscript. The Lean Hall reduction concerns the finite matching criterion. The separate finite-group Lean calculation certifies the local multiplication count.
