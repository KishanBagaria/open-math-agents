# How many primes could cover all append-three extensions?

Let \(p\) be a prime and let \(N_p(k)\) be the integer obtained by appending \(k\) copies of the decimal digit 3. The identity
\[
3N_p(k)+1=(3p+1)10^k
\]
also holds at \(k=0\), where \(N_p(0)=p\). OEIS asks whether every prime \(p\ge5\) has a prime extension at some positive length. A finite set providing a proper prime factor at every length would disprove the conjecture for that prefix. [OEIS A232210](https://oeis.org/A232210)

**No eight primes suffice.** For every prime prefix \(p\ne3\) and every set of at most eight primes coprime to ten, there are arbitrarily large \(k\) for which none of those primes divides \(N_p(k)\). Two proposed exceptional prefixes require at least 319 and 270 primes, respectively. Any covering of the tail for the third prefix below needs at least 161,201 primes.

| Prime prefix | Multiplicative order of 10 modulo \(3p\) | Minimum number of primes in any eventual cover |
| ---: | ---: | ---: |
| 26,293 | \(7\cdot313\) | 319 |
| 86,287 | \(2\cdot73\cdot197\) | 270 |
| 322,403 | \(161201\), prime | 161,201 |

The earlier reduction by retiredrats established that every such cover contains the prime prefix, and used a 3,358-entry table to exclude covers contained in that catalogue. The root desk notes also record the factorization of the order at 26,293. The bounds here allow every prime as a potential divisor. They follow from applying the Mycielski function bound for covers by residue classes. Lettl and Sun proved a general form in their Theorem 2.1. [Earlier reduction](https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/oeis-a232210.R2.lean), [Lettl and Sun](https://doi.org/10.4064/aa131-4-3)

## A uniquely covered exponent

For a prime \(q\) coprime to ten, put \(d_q=\operatorname{ord}_{3q}(10)\). The exponents at which \(q\) divides \(N_p(k)\) form one residue class modulo \(d_q\), or the empty set. Indeed the divisibility condition says \((3p+1)10^k\equiv1\pmod{3q}\). If one exponent satisfies that condition, it holds at a second precisely when the corresponding powers of ten agree modulo \(3q\). Every eventual finite covering therefore covers all exponents, including zero.

For a positive integer \(d\) write \(f(d)=\sum_{\ell\mid d}v_\ell(d)(\ell-1)\), summing over primes. Suppose one member of a cover by \(K\) residue classes is the only member at zero, and its modulus is \(d\). Then \(K\ge 1+f(d)\).

Choose a prime \(\ell\mid d\). Let \(T\) be the product of the moduli in the cover that are coprime to \(\ell\). Any class covering one of \(T,2T,\dots,(\ell-1)T\) has modulus divisible by \(\ell\). Otherwise the modulus divides \(T\), and that class would also contain zero. The \(\ell-1\) points have distinct nonzero residues modulo \(\ell\). Their covering classes are therefore distinct and miss all multiples of \(\ell\). Restrict the remaining cover to those multiples and divide their exponents by \(\ell\). The unique class at zero now has modulus \(d/\ell\), and the restricted cover has lost at least \(\ell-1\) classes. Iteration proves the bound. At exponent zero in the decimal sequence, the only possible covering prime is \(p\) itself. The three numerical bounds follow by substitution.

## The finite computation

Remove covering primes one at a time while the remaining set still covers. Each member \(q\) of the resulting irredundant cover has a private exponent. Translating by this exponent gives \(1+f(d_q)\le K\) for every retained prime. Since \(\ell\le 2^{\ell-1}\) for primes \(\ell\), each \(d_q\le 2^{K-1}\).

For \(K\le8\), exactly 28 positive integers satisfy the cost bound \(f(m)\le7\). The largest is 128. Every covering prime must divide the least common multiple of the integers \(10^m-1\) for these orders. This common multiple has 337 decimal digits and exactly 55 distinct prime factors. The largest prime factor is 515217525265213267447869906815873. The Lean checker verifies the factorization using recursive Lucas primality certificates and repeated squaring. The three factors of \(10^{64}+1\) are tabulated in the Cunningham tables. [Cunningham Project](https://homes.cerias.purdue.edu/~ssw/cun/oldp/dir60/up5.pdf), [factorization table](https://furano.uijin.com/math/pdf/20250824.pdf#page=2)

Every candidate prefix is itself one of those primes. For each of the 54 candidates other than 3, the kernel verifies a suffix of length at most four whose value is coprime to the entire common multiple. Periodicity propagates each escape to arbitrarily large lengths. This proves the eight-prime exclusion uniformly over all prime prefixes other than 3.

For any fixed \(K\) the same argument bounds every search involved. Put \(B=2^{K-1}\). Each prime in an irredundant cover, including the prefix, is smaller than \(10^B\). All its periods divide \(B!\), so coverage, overlap and private exponents can be tested within one period. If a covered extension is prime, it must equal a member of the cover. Its length is therefore less than \(B\). The submitted reduction splits the remaining finite tests for \(K\ge9\) into partitions and covers with an overlap. Its converse proves their equivalence to the exact finite-covering step. A prime extension for either proposed exceptional prefix remains open. [Exact Lean file](oeis-a232210.R2.H1.R1.lean)

## How often can a small cover occur?

For an integer \(K\ge1\), let \(\mathcal P_K\) be the prime prefixes other than 3 that admit an eventual cover with at most \(K\) primes. Every member divides \(10^m-1\) for some positive integer \(m\) with \(f(m)\le K-1\). This makes \(\mathcal P_K\) finite, and the product of its distinct primes divides \(\prod_{f(m)\le K-1}(10^m-1)\).

Put \(b=K-1\) and write each order as \(m=2^a u\) with \(u\) odd. Since \(f(m)=a+f(u)\),
\[
\sum_{f(m)\le b}m
=\sum_{\substack{u\text{ odd}\\f(u)\le b}}
u(2^{b-f(u)+1}-1)
<2^{b+1}\!\prod_{\ell\text{ odd prime}}\left(1-\frac{\ell}{2^{\ell-1}}\right)^{-1}.
\]
Unique prime factorization gives the Euler product by expanding its geometric factors. The factors at 3, 5 and 7 equal \(4,16/11,64/57\). For the rest, \(\sum_{\ell\ge11}\ell/2^{\ell-1}\le\sum_{j\ge9}j/2^{j-1}=5/64\). Each finite product of the corresponding \(1-\ell/2^{\ell-1}\) is at least one minus this sum. Thus the displayed Euler product is at most \(4(16/11)(64/57)(64/59)<8\). Taking base-ten logarithms in the divisibility bound yields
\[
\sum_{p\in\mathcal P_K}\log_{10}p<8\,2^K,
\qquad
\#\{p\in\mathcal P_K:p\ge X\}<\frac{8\,2^K}{\log_{10}X}
\quad (X>1).
\]

Consequently, given any function \(\omega(t)\to\infty\), a set of relative density one among primes has the following property: every eventual finite cover at prefix \(p\) contains at least \(\log_2 p-\omega(p)\) primes. Indeed in \([X,2X]\), a prefix violating this conclusion lies in \(\mathcal P_K\) with \(K=\lfloor\log_2(2X)-\inf_{t\ge X}\omega(t)\rfloor\), or there are no exceptions if \(K<1\). The number of exceptions is \(O(2^{-\inf_{t\ge X}\omega(t)}X/\log X)\), while the prime number theorem gives \(\pi(2X)-\pi(X)\sim X/\log X\). Summing over successive dyadic intervals gives relative density zero for the exceptions. This deduction uses the classical prime number theorem in addition to the formal covering bound. [NIST Digital Library of Mathematical Functions, §27.12](https://dlmf.nist.gov/27.12#E5)

### A stronger estimate from shifted primes

For every specified positive function \(\eta(t)\to0\), there is a relative-density-one set of prime prefixes \(p\) on which **every eventual finite cover contains more than \(p^{\eta(p)}\) primes**. The set of prefixes may depend on \(\eta\). All logarithms in this argument are natural. Pomerance and Shparlinski proved the corresponding nonsmoothness of the multiplicative order of 2 in Theorem 3 and its corollary, with a sharper quantitative estimate. Their small-order argument extends to any fixed integer base greater than one by replacing divisors of \(2^j-1\) with divisors of the corresponding base power minus one. The elementary estimate below suffices to transfer this classical phenomenon to the size of append-three covering systems. [Pomerance and Shparlinski, *Smooth Orders and Cryptographic Applications* (2002), Theorem 3](https://math.dartmouth.edu/~carlp/PDF/paper128.pdf#page=7)

For \(p>5\), the integer \(d_p\) is also the order of 10 modulo \(p\), since \(10\equiv1\pmod3\). Thus \(d_p\mid p-1\). Every prime divisor \(\ell\) of \(d_p\) forces a cover to have at least \(1+(\ell-1)=\ell\) members. Consider the prime prefixes in \((X,2X]\) with a cover of at most \(Y\) members, where \(2\le Y\le X^{1/8}\).

The number with \(d_p\le X^{1/3}\) is \(O(X^{2/3}/\log X)\): their distinct primes divide \(\prod_{m\le X^{1/3}}(10^m-1)\), whose logarithm is \(O(X^{2/3})\). For the rest, the entire \(d_p>X^{1/3}\) divides the part \(S_Y(p-1)=\prod_{\ell\le Y}\ell^{v_\ell(p-1)}\) of \(p-1\) supported on primes at most \(Y\). We therefore need an upper bound on
\[
\sum_{X<p\le2X}\log S_Y(p-1)
 =\sum_{\substack{\ell\le Y\\\ell\ \mathrm{prime}}}\log\ell
   \sum_{a\ge1}\#\{X<p\le2X:p\equiv1\pmod{\ell^a}\}.
\]
For \(\ell^a\le\sqrt X\), Brun–Titchmarsh bounds the inner count by \(O(X/(\varphi(\ell^a)\log X))\), with absolute constant. The sum over these prime powers is \(O(X\log(2Y)/\log X)\), since \(\sum_{a\ge1}1/\varphi(\ell^a)=\ell/(\ell-1)^2\) and \(\sum_{\ell\le Y}(\log\ell)/\ell\ll\log(2Y)\). The latter bound follows by partial summation from the Chebyshev bound \(\sum_{\ell\le y}\log\ell\ll y\). For \(\ell^a>\sqrt X\) there are at most \(2X/\ell^a\) positive multiples of \(\ell^a\) which could equal \(p-1\). Summing this geometric tail over all \(\ell\le Y\) adds at most \(4\sqrt X\,Y\log(2Y)\). [Montgomery and Vaughan, *The large sieve*, §1](https://doi.org/10.1112/S0025579300004708)

Each remaining covered prefix contributes at least \((\log X)/3\) to the displayed sum. Dividing the resulting count by \(\pi(2X)-\pi(X)\asymp X/\log X\) gives, uniformly for \(2\le Y\le X^{1/8}\),
\[
\frac{\#\{X<p\le2X:\ p\text{ has an eventual cover of size at most }Y\}}{\pi(2X)-\pi(X)}
\ll\frac{\log(2Y)}{\log X}.
\]
For the stated density-one conclusion take \(Y=\max(2,(2X)^{\sup_{t\ge X}\eta(t)})\), which eventually satisfies the upper restriction. The fraction tends to zero on each dyadic interval and hence among all primes up to \(X\). This analytic consequence uses Brun–Titchmarsh and the prime number theorem outside Lean.

Lean 4.33.1 checked the reduction, its converse, the eight-prime theorem and the three numerical lower bounds using only propositional extensionality, classical choice, and quotient soundness.
