# Signs of the first two 3-adic levels of central trinomials

Among \(0\le n<3^d\), for \(d\ge3\), the four exact counts are

| Residue | Number of indices |
|---|---:|
| \(T_n\equiv3\pmod9\) | \(2^{d-2}\) |
| \(T_n\equiv6\pmod9\) | \((d+1)2^{d-2}\) |
| \(T_n\equiv9\pmod{27}\) | \((d-2)(d+1)2^{d-5}\) |
| \(T_n\equiv18\pmod{27}\) | \(5(d-1)2^{d-4}\) |

Negative exponents in these expressions stand for rational powers, so the formula includes \(d=3,4\). The three rows other than residue 9 exclude every perfect power. Together these three classes rule out every exponent at \((9d+3)2^{d-4}\) indices.

Write \(A(u)\) for the number of carries when doubling \(u\) in base three, and \(R(u)\) for the number of consecutive runs of those carries. Write \(B_u=\binom{2u}{u}\) and \(U(v)=v/3^{v_3(v)}\bmod3\) for the 3-free sign of a positive integer. A factorial grouped in complete triples gives
\[
U(t!)=(-1)^{v_3(t!)+c_2(t)},
\]
where \(c_2\) counts ternary digits equal to two. Kummer's theorem gives \(v_3(B_u)=A(u)\). It follows that \((-1)^u U(B_u)=(-1)^{u+A(u)+c_2(2u)}=(-1)^{R(u)}\). For the last equality inspect one ternary digit. The sign contributed by the input digit, outgoing carry and indicator that the output digit equals two is negative precisely when a carry begins. The final carry is a digit one and does not affect the sign.

For a tested index put \(D_n=(n+1)C_{n-1}\), where \(C\) is Catalan. The kernel-checked congruence \((-4)^nT_n\equiv-2D_n\pmod{27}\) implies the first two valuation levels and signs can be computed from \(D_n\). Modulo three its normalized unit is multiplied by \((-1)^n\). For \(n=3u\) or \(3u+1\), one obtains valuation \(A(u)\) and sign \((-1)^{R(u)}\) on these levels. For \(3u+2\) one obtains valuation \(1+A(u)+v_3(u+1)\) and sign \((-1)^{R(u)}U(u+1)\). For the first case use \(B_{n-1}=nB_n/[2(2n-1)]\). The other two cases follow from the ternary expansions of \(n-1\) and \(2(n-1)\). The index zero is a unit. In the last class, valuation two cannot arise from a zero-carry word with \(v_3(u+1)=1\), because zero-carry words have no ternary digit two.

Write \(L=d-1\) so \(u\) is an \(L\)-digit ternary word padded with leading zeros. The number of one-carry words is \((L+1)2^{L-2}\). If its carry is last there are \(2^{L-1}\) possibilities. Otherwise the initiating digit must be two, the following digit zero, and every other digit zero or one.

For valuation one the \(3u,3u+1\) cases have negative sign. In the remaining case the digits of \(u\) are all zero or one, and the two choices for the least digit contribute opposite signs.

For valuation two and \(n=3u,3u+1\), negative sign means the two carries are consecutive. There are \(L2^{L-2}\) such words. If the run ends at the highest digit there are \(2^{L-1}\) words, and at each of the other \(L-2\) positions there are \(2^{L-2}\). For \(n=3u+2\) with valuation two, \(u\) has one carry and least digit zero or one. The negative sign requires the least digit zero, giving \(L2^{L-3}\) words. Combining yields \(5L2^{L-3}\) negative unit signs.

Finally all two-carry words number \((L^2+7L-2)2^{L-5}\). Besides the consecutive runs, separated carries ending at the top contribute \((L-2)2^{L-3}\), and those both below the top contribute \(\binom{L-2}{2}2^{L-4}\). At \(L=2\) there are no separated runs and the two consecutive runs are the words 12 and 22. At \(L=3\) the sole separated pair uses the bottom and top digits. Counting both signs and subtracting the negative count gives the displayed residue-9 formula. These sign calculations are mathematical deductions from the certified Catalan congruence. The accompanying program independently checked the four formulas through \(d=8\) from the original recurrence.
