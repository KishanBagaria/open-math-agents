# Testing both index obstructions with digits alone

Let \(D_n=(n+1)C_{n-1}\), where \(C_k\) is the Catalan number. For \(n\ge1\), put \(m=n-1\) and let \(k\) be the number of carries, counted by positions, in adding \(m+m\) in base three. Write \(c_2(t)\) for the number of ternary digits equal to two. Write \(\delta(t)=1\) when the least significant nonzero ternary digit of the positive integer \(t\) is two, and zero otherwise.

Then
\[
v_3(D_n)=k+v_3(n+1)-v_3(n),\qquad
\frac{D_n}{3^{v_3(D_n)}}\equiv(-1)^{k+c_2(2m)+\delta(n+1)+\delta(n)}\pmod 3.
\]
Kummer's theorem gives the valuation \(k\) of \(\binom{2m}{m}\), and \(D_n=(n+1)\binom{2m}{m}/n\). To get the unit sign, group the positive integers through \(t\) according to their power of three. The nonmultiples of three in each complete block of length three contribute \(-1\) modulo three. A residual block contributes \(-1\) precisely when its length is two. Repeating at \(\lfloor t/3\rfloor\) shows that the 3-free part of \(t!\) is \((-1)^{v_3(t!)+c_2(t)}\) modulo three. Apply this to the factorials in the central binomial coefficient. The denominator contributes a square unit. Multiplication by the unit of \((n+1)/n\) gives the displayed sign. [Kummer's theorem and its extensions](https://arxiv.org/abs/1409.3820)

Consequently one can apply the entire modulo-27 and modulo-four sieve in time proportional to the number of ternary and binary digits, without evaluating \(T_n\), \(C_{n-1}\), or a factorial. Exact valuation one eliminates every power. At exact valuation two only a square survives, and only when the displayed sign exponent has the same parity as \(n\) and \(s_2(\lfloor n/2\rfloor)\) is even. At all other valuations an odd binary digit sum still rules out every even exponent.

The single-file Lean reduction verifies the congruences and the perfect-power implications using \(D_n\) directly. This digit algorithm and its derivation accompany that proof. The separate executable verifies its predicted valuations and signs against exact Catalan integers through 2,000 and its exclusions through 10,000 against the exact trinomial recurrence.
