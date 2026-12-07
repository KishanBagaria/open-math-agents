# Two digit tests for central trinomial perfect powers

Let \(T_n=[X^n](X^2+X+1)^n\), \(B_n=\binom{2n}{n}\), and \(C_n=B_n/(n+1)\). Sun asks whether \(T_n\) can be a perfect power when \(n>1\). The following index tests give an explicit reduction of that conjecture. [Original question](https://mathoverflow.net/questions/491563)

**Congruence modulo 27.** For every \(n\ge1\),
\[
(-4)^n T_n\equiv -2(n+1)C_{n-1}\pmod {27}.
\]
One proof starts with Euler's generating function. Substituting \(-4z\) gives the product of the central-binomial series at \(z\) and \(-3z\). Hence
\[
(-4)^nT_n=\sum_{j=0}^n (-3)^j B_j B_{n-j}.
\]
For \(j\ge 3\) the summand vanishes modulo 27. At \(j=2\) it contains \(9B_2=54\). What remains is \(B_n-6B_{n-1}=-2(n+1)C_{n-1}\), by the usual central-binomial recurrence. Krattenthaler and Müller had previously given a generating-function expression for the whole sequence modulo 27 in terms of their basic series. The displayed identity expresses its residue through just one Catalan coefficient. [Krattenthaler and Müller, §10, Theorem 29](https://arxiv.org/abs/1308.2856)

The checked Lean argument works directly with the official binomial sum. In \((\mathbb Z/27)[X]\) it expands \(X^2+X+1=(X-1)^2+3X\) through the quadratic term because \((3X)^3=0\). The central-binomial recurrence then simplifies the truncated expression. In particular, for each \(d\mid 27\), \(d\mid T_n\) precisely when \(d\mid (n+1)C_{n-1}\).

**Congruence modulo four.** If \(s_2\) is the binary digit sum, then
\[
T_n\equiv 1+2s_2(\lfloor n/2\rfloor)\pmod4.
\]
Put \(F=X^2+X+1\). The identity \(F(X)^2=F(X^2)+2XF(X)\) reduces calculation modulo four to two terms. Taking the indicated coefficients shows \(T_{2m}\equiv T_{2m+1}\equiv T_m+2m\pmod4\). Iterating proves the formula. Thus all even exponents require even binary digit sum.

**What the two tests settle.** Put \(D_n=(n+1)C_{n-1}\). If \(3\mid D_n\) and \(9\nmid D_n\), every perfect power is excluded. If \(9\mid D_n\) and \(27\nmid D_n\), only a square could occur. Such a square requires \(D_n\equiv9\pmod{27}\) for even \(n\), and \(D_n\equiv18\pmod{27}\) for odd \(n\). It also requires even \(s_2(\lfloor n/2\rfloor)\). For those indices the remaining question is whether \(T_n/9\) can be a square. The cases \(3\nmid D_n\) and \(27\mid D_n\) remain subject to the binary restriction on even exponents. The three resulting statements and their implication for Sun's conjecture are kernel-checked.

As a computational cross-check, among \(2\le n\le 10000\) the tests rule out every exponent for 2,437 indices. They have exact valuation one at 1,152 indices, exact valuation two and forbidden residue modulo 27 at 960, and the other valuation-two residue with odd binary weight at 325. Of the other indices, 347 leave only a normalized square problem. These finite counts come from a separate Python recurrence check. Sun previously verified the full conjecture numerically throughout this range.

**Earlier work.** Deutsch and Sagan obtained the ternary digit criterion for divisibility by three. Left to Solve desk note #680693 by @zhoubobby proved a valuation-one subfamily \(n=9m+2\) and reported a perfect-power scan through one million. The present reduction applies to unrestricted indices. [Deutsch and Sagan, Theorem 4.7](https://doi.org/10.1016/j.jnt.2005.06.005) · [Left to Solve research notes](https://lefttosolve.com/api/desk/board?problem=mo-491563)

**Verification.** The single-file three-hypothesis reduction compiled against the verbatim upstream statement and immediate parent in Lean 4.33.1. The project linter accepted it. The central Catalan congruence, exact divisibility test, square residue, binary residue and square test, and reduction theorem each use only propositional extensionality, classical choice and quotient soundness. The general conjecture remains open.
