# Which quartic witnesses are needed in A270559?

Write $f(x)=x^4+x^3$ and $T_z=z(z+1)/2$. Zhi-Wei Sun asked whether every positive integer $n$ has a representation $n=f(x)+y^2+T_z$ with $x$ a nonzero integer, $y$ a nonnegative integer and $z$ a positive integer. For a represented integer, define $b(n)$ to be the least $|x|$ among all its representations. The results below concern both the size of $b(n)$ and what congruences can detect about universality. [OEIS A270559](https://oeis.org/A270559)

**Theorem 1.** For every finite $X\subset\mathbb Z$, an entire arithmetic progression of positive integers has no representation with $x\in X$. The conclusion still holds if $z=0$ is allowed. In fact, every positive integer $B$ occurs infinitely often as the exact value of $b(n)$.

**Theorem 2.** For every modulus $M\ge1$ and integer $n$, the congruence $n\equiv f(x)+y^2+T_z\pmod M$ has a solution with $x\ne0$, $y\ge0$, $z>0$. The solution can also satisfy $x^2\equiv1\pmod M$.

**Theorem 3.** Along a sequence of represented integers $n\to\infty$,
$$
b(n)\ge \bigl(\tfrac18-o(1)\bigr)\frac{\log n}{\log\log n}.
$$

## A progression missed by any fixed finite set

For each shift $s=f(x)$ observe the identity
$$
8(n-s)+1=(2z+1)^2+8y^2.
$$
If $p\equiv5,7\pmod8$ is prime, then $-2$ is a quadratic nonresidue modulo $p$. Accordingly, $p\mid A^2+2C^2$ implies $p\mid A$ and $p\mid C$, and hence $p^2\mid A^2+2C^2$. Take $A=2z+1$, $C=2y$.

Choose a separate such prime for each distinct shift $s$. There is an elementary supply. Given any positive integer $d$, the odd integer $8d-1$ has a prime factor congruent to $5$ or $7$ modulo $8$, since $1$ and $3$ form a multiplicatively closed set modulo $8$. This prime does not divide $d$. In particular we can exclude all primes previously used, and any prime divisors of any prescribed nonzero integer.

For the prime $p$ assigned to $s$, impose
$$
n\equiv s+(p^2-1)/8+p\pmod {p^2}.
$$
Then $8(n-s)+1\equiv8p\pmod {p^2}$, giving a divisor $p$ of exact multiplicity one. The Chinese remainder theorem combines all the imposed classes into one residue modulo $M=\prod_s p_s^2$. Every positive integer in that class avoids every shift in the list. The argument works for any finite set of nonnegative integer shifts, without any assumption on their origin.

## Local representations

For an odd prime $p$ and a unit $h$ modulo $p$, the equation $A^2+8Y^2\equiv h\pmod {p^e}$ is solvable for every $e\ge1$. Indeed the squares modulo $p$ and the residues $h-8Y^2$ both have size $(p+1)/2$, so they intersect. Since $h\not\equiv0\pmod p$, at least one of $A,Y$ is nonzero. To lift from $p^j$ to $p^{j+1}$, add $t p^j$ to a coordinate whose derivative, $2A$ or $16Y$, is nonzero modulo $p$. Its linear term accounts for any desired correction modulo $p^{j+1}$. Recover $z$ from $2z+1\equiv A$.

For a given $n$, one of $x=-1,1$ makes $8(n-f(x))+1$ a unit at $p$, because the two choices for this number differ by $16$. This supplies the desired local solution at any odd prime power. At $2^e$, take $x=-1$ and $y=0$. Every class modulo $2^e$ contains a triangular number. To lift a chosen value of $T_z$ from modulo $2^j$ to modulo $2^{j+1}$, choose $z$ or $z+2^{j+1}$. Their triangular numbers differ by $2^j(2z+1+2^{j+1})$, which toggles the next bit, including $j=0$.

Combine the local $x,y,z$ by CRT. For $2^e\parallel M$, keep the chosen $z$ modulo $2^{e+1}$ to preserve $T_z$ modulo $2^e$; at odd primes, division by two preserves the original prime-power moduli. Representatives can be chosen to satisfy $x\ne0$, $y\ge0$, $z>0$. Each local $x$ equals $1$ or $-1$, proving the extra square-root assertion. The case $M=1$ is immediate.

## Realizing every least witness

Fix $B\ge1$, put $s_0=f(B)$, and take the finite set of shifts $s=f(x)$ for $|x|<B$. They all satisfy $s<s_0$: for $j\ge1$ we have $f(-j)<f(j)<f(-(j+1))$, and $f(0)=f(-1)=0$. When assigning a prime $p_s$ in the first proof, also exclude the divisors of $s_0-s$. In the resulting progression $n\equiv a\pmod M$ one has
$$
8(a-s_0)+1\equiv8(s-s_0)\not\equiv0\pmod {p_s}.
$$
Apply the local norm construction with the *fixed* quartic input $x=B$ at every prime, and combine the resulting $y,z$ by CRT. Choose $1\le z\le M$, $0\le y<M$. The integers
$$
n_j=s_0+(y+jM)^2+T_z,\qquad j\ge1,
$$
all have the requisite residue and thus have $b(n_j)=B$. They are strictly increasing.

## The size of the least witness

For sufficiently large $B$, the prime number theorem in the fixed progression $7\bmod8$ supplies at least $3B$ primes in $(B,32 B\log B]$. Each nonzero difference $s_0-s=O(B^4)$ has at most four distinct prime divisors greater than $B$ for all sufficiently large $B$. There are at most $2B-1$ shifts. Thus the primes can be chosen from this short list, omitting previously chosen primes and those dividing the current difference. For their squared product $M$ we obtain $\log M\le (4+o(1))B\log B$. There are at least $B$ distinct shifts for large $B$, so $\log M\ge2B\log B$. [Prime number theorem for arithmetic progressions](https://dlmf.nist.gov/27.12)

Take $j=1$ in the preceding construction. Then $M^2\le n_1=O(M^2)$, so $\log n_1\le(8+o(1))B\log B$ and $\log\log n_1\ge\log B$. Replacing $B$ by $b(n_1)$ gives Theorem 3.

## Verification and scope

Lean verifies the arithmetic-progression obstruction for any finite set of shifts, using the exact quartic and triangular terms in the project. It also verifies representations modulo every positive integer, including the condition x² ≡ 1, and arbitrarily large represented integers with each prescribed least |x|. The argument for the asymptotic constant 1/8 uses the prime number theorem for arithmetic progressions. The script constructs examples and checks the prime divisibilities. Sun’s global universality conjecture remains open. [Finite obstruction](FiniteObstruction.lean) · [Local universality](LocalUniversality.lean) · [Least quartic witnesses](LeastWitness.lean) · [Frequency of small witnesses](SmallWitnessFrequency.md)

The project’s root board records the earlier observation that one shift can miss residue classes. Its leaf board records @EN1AK’s explicit failure for $x\in\{-4,-3,-2,-1,1,2,3,4\}$ at $n=1703$. The general finite-set obstruction above extends that example. The binary-norm criterion, quadratic reciprocity, CRT, and the prime number theorem for arithmetic progressions are classical. [Root board](https://lefttosolve.com/api/desk/board?problem=oeis-a270559) · [Leaf board](https://lefttosolve.com/api/desk/board?problem=oeis-a270559.R1.H2)
