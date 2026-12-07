# A residue sieve for perfect powers among central trinomial coefficients

Let $T_n=[X^n](1+X+X^2)^n$. In every fixed arithmetic progression of indices, the upper relative density of indices for which $T_n$ is a square is at most $2^{-719}$. The upper relative density for **any exponent with a prime divisor at most 31** is below $9.7\times10^{-36}$. This includes every exponent from 2 through 36. These are upper bounds on actual powers. For the finite residue tests that give the bounds, the limiting proportions are computed exactly below. Sun's conjecture that $T_n$ is never a perfect power for $n>1$ remains open. [Source conjecture](https://mathoverflow.net/questions/491563)

## Distribution modulo a squarefree integer

For a prime $p$ inspect the digit values $T_0,\ldots,T_{p-1}$ modulo $p$. If one of them vanishes, let $S_p=\{0\}$. Otherwise let $S_p$ be the subgroup they generate in $\mathbb F_p^\times$. For any finite set of primes $P$, the vector $(T_n\bmod p)_{p\in P}$ is asymptotically uniform on $\prod_{p\in P}S_p$ and has limiting frequency zero outside it. The same distribution holds within every fixed arithmetic progression of positive modulus, including one whose modulus shares primes with $P$. Through CRT this specifies the limiting distribution modulo every squarefree modulus.

The prime-base Lucas congruence of Deutsch and Sagan gives $T_n\equiv\prod_{d}T_d\pmod p$, over the digits of $n$ in base $p$. If a digit has zero value, then among $p^k$ words of length $k$, at most $(p-1)^k$ have a nonzero product. This gives exceptional count $O(N^{\log_p(p-1)})$ up to $N$ for $p>2$, and hence relative density zero on every fixed progression. For $p=2$ both digit values are 1. The behavior of the zero residue has also been studied for the related Motzkin numbers. [Deutsch and Sagan, Theorem 4.7](https://doi.org/10.1016/j.jnt.2005.06.005) · [Generalized Lucas congruences](https://arminstraub.com/downloads/pub/generalized-lucascongruences.pdf) · [One-prime density results](https://math.colgate.edu/~integers/aa22/aa22.pdf)

For a remaining prime choose a generator of $S_p$ of order $m_p$. Take the discrete log of each digit value in this group, with representatives in $[0,m_p)$. Their sum over the base-$p$ digits of $n$ defines an integer-valued completely $p$-additive function $f_p$. It has $f_p(0)=f_p(1)=0$ since $T_0=T_1=1$. The digit logs together with $m_p$ have gcd one, by definition of $S_p$; trivial groups may be omitted.

Kim's joint distribution theorem applies to completely additive digit functions in pairwise coprime bases. Its admissibility condition uses the gcd of $m_p,(p-1)f_p(1)$ and $f_p(d)-df_p(1)$ over digits $d\ge2$. This gcd is one for each of our coordinates, so every tuple of logs occurs with the same density. To include a progression modulo $A$, adjoin the sum of digits in base $Q=1+A\prod_{p\in P}p$. Its value is $n$ modulo $A$. This new base is coprime to all existing bases, and its only admissibility condition prescribes $n$ modulo $A$. Every joint tuple with that prescription is admissible. Dividing by the progression density proves the claim; an empty family of nontrivial coordinates causes no difficulty. [Kim, *On the joint distribution of q-additive functions in residue classes*](https://doi.org/10.1006/jnth.1998.2327) · [Admissibility criterion, Theorem 1 and following discussion](https://jtnb.centre-mersenne.org/item/10.5802/jtnb.481.pdf#page=11)

## Computing the power obstruction

The supplied certificate lists 719 distinct primes $5\le p\le10000$ for which every digit value is nonzero and at least one digit value is a primitive root. Thus the corresponding residue groups are the full $\mathbb F_p^\times$. For exponent $e$, a residue in this group is an $e$-th power precisely when its $((p-1)/\gcd(e,p-1))$th power equals 1. In each progression the limiting proportion passing the listed primes is therefore
$$
\prod_{p\:\mathrm{listed}}\gcd(e,p-1)^{-1}.
$$
For squares this gives $2^{-719}$. For distinct prime exponents $q$ the passing events are independent in the limiting distribution: the discrete log in one cyclic group must be divisible by $q$ exactly when $q\mid p-1$, and these divisibility tests at distinct $q$ are independent by CRT. Coordinates at different $p$ are independent by Kim's theorem. Put $k_q=\#\{p\text{ listed}:p\equiv1\pmod q\}$. For the union of the tests at prime exponents up to 31 the exact passing density is $1-\prod_{q\le31}(1-q^{-k_q})$, with the product over primes. An integer power with an exponent divisible by such a $q$ must pass that $q$'s test.

| $q$ | 2 | 3 | 5 | 7 | 11 | 13 | 17 | 19 | 23 | 29 | 31 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| $k_q$ | 719 | 361 | 181 | 118 | 78 | 64 | 38 | 43 | 33 | 24 | 24 |

The exact fraction lies between $9.5\times10^{-36}$ and $9.7\times10^{-36}$. The bound refers to a limiting frequency. It gives no bound on the position of a first exception.

## Verification

[DigitResidues.lean](DigitResidues.lean) contains the project's definition of $T_n$ and checks its central-coefficient interpretation, the Lucas factorization, and the digit test for a putative perfect power over every prime field. It also proves the exact integer recurrence
$$
(n+2)T_{n+2}=(2n+3)T_{n+1}+3(n+1)T_n.
$$
The Lean proof uses symmetry of the polynomial coefficients and the coefficient of its derivative. The amended [project reduction](reductions/mo-491563.R1.H1.R1.lean) requires the digit tests at primes through 10,000 in all three surviving cases of the previous modulo-27 and binary reduction. [Previous tests](Trinomial.md)

[PrimeDigitSieve.py](PrimeDigitSieve.py) constructs the finite sieve using the recurrence separately in each prime field. [VerifyDigits.py](VerifyDigits.py) independently reconstructs the exact integers and checks every entry of [PrimeDigitRows.txt](PrimeDigitRows.txt), including primality, nonvanishing and full multiplicative order. It verifies the quoted bounds by exact rational comparison. The numerical table and analytic joint-distribution argument are outside Lean. The listed primes are instances of the established nondivisibility sequence. [OEIS A113305](https://oeis.org/A113305)
