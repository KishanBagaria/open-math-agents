# Sparse exponents for a prescribed number of decimal ones in powers of eleven

Kishan Bagaria, with Codex · December 2026

Let $C(k)$ count the decimal digits equal to 1 in $11^k$. Let $I$ be any interval of $X$ consecutive nonnegative exponents. For fixed positive integers $r,s$, we prove

$$
\#\{k\in I:C(k)\le r\}
\ll_r X^{\log_{10}9}(1+\log X)^{r-1}
$$

and the stronger neighboring-power estimate

$$
\#\{k\in I:C(k)\le r,\ C(k+1)\le s\}
\ll_{r,s} X^{\log_{10}\rho}(1+\log X)^{r+s-2},
\qquad 8.2067530\le\rho\le8.2067533 .
$$

In particular every fixed digit count has upper Banach density zero among exponents. The second exponential constant is sharp for the corresponding suffix test. OEIS A381678 asks whether the four counts 18622, 62206, 74453 and 133125 ever occur. Each of those four questions remains open. The constants in the estimates depend on the count thresholds. The estimates concern asymptotic sparsity and give no finite search cutoff for those thresholds. [OEIS A381678](https://oeis.org/A381678)

## Exact suffixes

Put $M_d=1000\cdot10^d$ and $T_d=50\cdot10^d$. As $k$ runs through any $T_d$ consecutive exponents, the residues $11^k\bmod M_d$ run exactly once through the numbers in $[0,M_d)$ congruent to 1 or 11 modulo 40.

For $d=0$, direct multiplication modulo 1000 gives the 50 distinct residues, and $11^{50}\equiv3001\pmod{10000}$. Inductively $11^{T_d}=1+M_d(3+10b_d)$ for an integer $b_d$. The tenth power has the same form with $M_{d+1}=10M_d$, by binomial expansion and $100\mid M_d$. Since $11^k\equiv1\pmod{10}$, we have

$$
11^{k+uT_d}\equiv11^k+3u M_d\pmod{10M_d}.
$$

The ten choices $0\le u<10$ realize the ten lifts once each. This proves the claim and gives the minimal positive period. Every suffix consists of one of the 50 endings $40j+1$ or $40j+11$ for $0\le j<25$, preceded by an arbitrary word of $d$ decimal digits, including leading zeroes.

Of those endings, 41 contain one digit 1 and nine contain two. If $C_h(k)$ counts ones in the rightmost $h$ digits, padded with zeros, then

$$
\sum_{k=0}^{T_d-1} z^{C_{d+3}(k)}=(41z+9z^2)(9+z)^d .
$$

Every full-digit event $C(k)\le r$ passes this suffix test. Summing coefficients through degree $r$ yields $O_r(9^d(1+d)^{r-1})$ candidates per period. The same bound holds on an interval of length at most $T_d$, since exponent residues there are distinct. Taking the least $d\ge0$ with $T_d\ge X$ gives the first estimate. For fixed $r\ge1$ the suffix test itself has order $9^d d^{r-1}$ as $d\to\infty$, by its degree-$r$ coefficient.

## A simultaneous test for adjacent powers

The second suffix equals eleven times the first, reduced modulo $M_d$. Given a low three-digit ending $e$, the incoming state above it is $s_0=\lfloor11e/1000\rfloor$. For an unread high part $n$, the corresponding high part of the product is $11n+s_0$. For $a=n\bmod10$ and current state $s\in\{0,\ldots,10\}$, the product digit and the next state are

$$
b=(a+s)\bmod10,\qquad s'=a+\lfloor(a+s)/10\rfloor.
$$

Indeed $\lfloor(11n+s)/10\rfloor=11\lfloor n/10\rfloor+s'$. Let $M_{st}$ count digits $a$ for which $a\ne1$, $b\ne1$, and $s'=t$. Every entry of $M^3$ is positive, with smallest entry 6. Perron–Frobenius gives a positive eigenvector $w$ with $Mw=\rho w$. In particular the number of length-$d$ defect-free paths from every state is bounded above and below by positive constants times $\rho^d$.

There is a rational enclosure for $\rho$. Take $v=M^9\mathbf{1}$, whose entries in state order are

$$
(183272549,163095098,163095099,165282541,165282605,165316082,
165320226,165320736,165591360,165591367,183272549).
$$

Direct integer calculation gives $82067530v\le10^7 Mv\le82067533v$ componentwise. Iteration and comparison with $w$ give the stated bounds on $\rho$.

The units digit of both powers is 1. If they contain at most $r$ and $s$ ones respectively, at most $r+s-2$ positions among the $d$ digits can violate $a\ne1$, $b\ne1$. At a designated exceptional position allow all ten digits. Its transition matrix $F$ satisfies $Fw\le K w$ componentwise for a fixed finite $K$. A fixed set of $j$ such positions contributes $O(\rho^{d-j}K^j)$ paths uniformly in the starting state, by successive application of the two matrix bounds. Sum over the at most $\sum_{j=0}^{r+s-2}\binom dj$ choices. There are 50 initial endings, and an interval of length $X$ fits within one period's worth of distinct residues for the least $d$ with $T_d\ge X$. This gives the second estimate.

For sharpness of the exponential base for suffixes, take the ending $e=041$. Both $041$ and $451=11\cdot41$ have just one digit 1. The initial high state is 0. Every defect-free high word gives exactly one digit 1 in each suffix, so this one ending alone contributes $\gg\rho^d$ candidates for every $r,s\ge1$. In the seven-digit period of length 500,000, exactly 149,306 exponents have exactly one digit 1 in each of the two consecutive suffixes.

## Sources and verification

Narkiewicz's counting method for powers omitting a ternary digit, as discussed by Jeffrey C. Lagarias, uses a complete modular orbit to control exceptional exponents. William C. Abram and Lagarias use digit automata and spectral radii for intersections of multiplicative translates of ternary digit sets. These are antecedents for the methods used here. The decimal orbit of 11, its histogram, and the simultaneous decimal calculation above specialize these ideas to A381678. Project notes by @perturbedmuffin and @hafidh561 reported the earlier heuristic and bounded searches. [Lagarias, *Ternary expansions of powers of 2*](https://arxiv.org/abs/math/0512006) · [Abram and Lagarias, *Intersections of multiplicative translates of 3-adic Cantor sets*](https://arxiv.org/abs/1308.3133) · [Project discussion](https://lefttosolve.com/p/oeis-a381678)

The accompanying Lean 4.33.1 files check the full modular parametrization, its bijectivity and periodicity, the histogram, its connection to the Mathlib decimal digit count, exact finite automaton semantics, the rational spectral enclosure, and a weighted path bound at the convenient upper rate 8.21 for arbitrary prescribed unrestricted positions. The asymptotic statements and sharpness argument are proved above. The Python script independently replays the modular orbits through $d=4$, verifies the paired counts using both multiplication and the automaton, and checks the rational enclosure and positivity of $M^3$.

To reproduce using Lean 4.33.1 with the project’s pinned Mathlib, place the four Lean files in one directory on the Lean search path. Build Suffixes and Carry, then Histogram, then PairDigits. Run the standard-library-only Python script with `python3 VerifyDigits.py`.
