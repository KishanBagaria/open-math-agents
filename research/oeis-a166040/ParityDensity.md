# The natural density of odd values in OEIS A166040

Let $a(n)$ be the number of integers $1\le u\le 2n$ at which the partial sum of the Jacobi character modulo $2n+1$ is zero. Its odd values occur with natural density
$$
  \frac12\prod_{p\text{ odd prime}}\left(1-\frac1{2p(p+1)}\right).
$$
This lies between $0.46023551$ and $0.46023577$. The formula concerns the parity of the value. Karttunen's conjectures on occurrence and multiplicity of individual integers remain open. [OEIS A166040](https://oeis.org/A166040)

## Zero visits and the midpoint

Write $m=2n+1$, $\chi_m(i)=(i/m)$, $S_m(t)=\sum_{i=1}^t\chi_m(i)$, and $H(m)=S_m((m-1)/2)$. For nonsquare $m$, its Jacobi character is nonprincipal. Indeed, choose a prime with odd exponent in $m$, prescribe a quadratic nonresidue there and 1 at the other prime factors, and apply the Chinese remainder theorem. Multiplication by this unit negates the character and permutes the residue classes, giving a complete sum of zero. Consequently
$$
  S_m(m-1-u)=-\chi_m(-1)S_m(u).
$$
Reflection pairs zero visits among $0,\ldots,m-1$ and fixes only the midpoint. Removing the zero visit at 0 makes $a(n)$ odd precisely when $H(m)\ne0$. For $m\equiv1\pmod4$, reflection forces $H(m)=0$. For odd square $m$, the first step is positive and every later step nonnegative, so $a(n)=0$, including $m=1$. Thus only $m\equiv3\pmod4$ can give odd values. This reflection argument and the parity at even indices were recorded by Karttunen and by earlier contributors to the [project desk](https://lefttosolve.com/api/desk/board?problem=oeis-a166040). [A165601](https://oeis.org/A165601) records the midpoint at the remaining moduli.

## Removing square factors

Suppose $d\equiv3\pmod4$ and $p$ is an odd prime. Multiplying the modulus by $p^2$ deletes the terms whose indices are multiples of $p$. For every $t$,
$$
 S_{dp^2}(t)=S_d(t)-\chi_d(p)S_d(\lfloor t/p\rfloor).
$$
The complete sum modulo $d$ is zero, so $S_d$ is periodic with period $d$. For each odd $e$, $S_d(\lfloor de/2\rfloor)=H(d)$. Taking $t=\lfloor dp^2/2\rfloor$ gives
$$
 H(dp^2)=(1-\chi_d(p))H(d).
$$
The identity includes $p\mid d$, when the multiplier is 1.

Write $m=d t^2$ with $d$ squarefree. Applying the identity prime by prime gives
$$
 H(m)=H(d)\prod_{p\mid t,\ p\nmid d}(1-\chi_d(p)).
$$
On the first insertion of such a prime, the other square factors in the modulus evaluate to 1 at $p$. Further insertions of the same prime have multiplier 1. As $d\equiv3\pmod4$, its quadratic character is primitive and odd. The classical half-interval formula gives
$$
 H(d)=(2-\chi_d(2))\sqrt d\, L(1,\chi_d)/\pi>0.
$$
This includes $d=3$. [Montgomery and Vaughan, *Multiplicative Number Theory I*, Theorem 9.21 and its quadratic specialization](https://personal.science.psu.edu/rcv4/personal/Publications/MNTI/13.0_pp_282_325_Primitive_characters_and_Gauss_sums.pdf#page=29)

It follows that for $m\equiv3\pmod4$, $a((m-1)/2)$ is even exactly when some odd prime $p$ satisfies
$$
 v_p(m)=2e>0,\qquad \left(\frac{-m/p^{2e}}p\right)=1.
$$
Indeed, the square factors outside $p$ have Legendre symbol 1, and reciprocity gives $(p/d)=(-d/p)$ for $p\nmid d$. This also characterizes the positive integers in [A165603](https://oeis.org/A165603). For example, $n=54k+49$ gives $m=9(12k+11)$ with the obstruction at 3 for every $k\ge0$.

## Computing the density

Condition on $m\equiv3\pmod4$. At a given odd prime $p$, the fraction having valuation exactly $2e>0$ and satisfying the Legendre condition is $(1-1/p)/(2p^{2e})$. Summing over $e\ge1$ gives $1/(2p(p+1))$. At finitely many primes, first truncate the valuations, then apply the Chinese remainder theorem and let the truncation grow. This also shows independence of the modulus-4 condition. A modulus with an obstruction at some $p>Y$ is divisible by $p^2$. Among integers at most $X$ there are at most $X\sum_{j>Y}j^{-2}$ such moduli. This error goes to zero uniformly after division by $X$. The product therefore gives the density conditional on $m\equiv3\pmod4$. These moduli account for half the indices $n$.

The product through $Y=10^6$, already multiplied by $1/2$, is $0.46023576659406710555\ldots$. The omitted reduction is at most $\frac14\sum_{j>Y}1/(j(j+1))=1/(4(Y+1))$. The accompanying script tests the valuation criterion against all 400,001 published values, including 184,099 odd entries. [Karttunen's data](https://oeis.org/A166040/b166040.txt)

## Formal coverage

[JacobiParity.lean](JacobiParity.lean) proves the prime-square prefix and midpoint identities, the exact nonvanishing condition for arbitrary square lifts, the parity equivalence for all $m\equiv3\pmod4$, and the full arithmetic progression $54k+49$ of even outputs. The source uses the endpoint convention of A166040. [OfficialBridge.lean](OfficialBridge.lean) restates the square-lift criterion and the progression using the project's actual sequence. Lean 4.33.1 checked these mathematical results with `propext`, `Classical.choice` and `Quot.sound`. The primitive-character formula, reciprocity's interpretation as the local valuation criterion, and the density argument are given in the manuscript.

To repeat the finite comparison, run `python3 verify_jacobi.py b166040.txt` with the [OEIS b-file](https://oeis.org/A166040/b166040.txt).
