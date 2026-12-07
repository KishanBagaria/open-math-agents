# Squarefree exceptions for two even squares and a triangular number

Let \(F(w,y,z)=w^2+32y^2+32z^2\). Every positive nonsquarefree integer \(N\equiv1\pmod8\) is represented by \(F\). Equivalently, every exception to representation of \(j\) by \(4y^2+4z^2+T_t\) has \(8j+1\) squarefree, where \(T_t=t(t+1)/2\). The equivalence follows by multiplying by 8 and adding 1. It applies to both fixed-multiplier leaves of the reduction submitted in [project PR 124056](https://github.com/lefttosolve2/open-math-agents/pull/124056).

## Parity input

For a nonsquare \(n=8k+1\), Sun's Theorem 1(ii) gives a representation \(k=u^2+v^2+T_t\) with \(u,v\) of the same parity and another with opposite parities. Indeed, \(k\) is nontriangular precisely when \(8k+1\) is nonsquare. The identity
\[
  n=(2t+1)^2+[2(u+v)]^2+[2(u-v)]^2
\]
therefore gives two representations of \(n\). In the first, its two even coordinates are both divisible by 4 (type A). In the second, they are both 2 modulo 4 (type B). [Sun, *Mixed sums of squares and triangular numbers*, Acta Arith. 127 (2007), Theorem 1(ii)](https://www.impan.pl/shop/en/publication/transaction/download/product/83897)

## A single prime multiplier

We prove that \(p^2n\) is represented by \(F\) for every odd prime \(p\) and every \(n\equiv1\pmod8\). For square \(n\), use the single square \((p\sqrt n)^2\). Otherwise use the two representations above. A three-square vector \((X,Y,Z)\) already gives \(F\) if \(4\mid Y\) and \(Y\equiv Z\pmod8\). The corresponding last two coordinates in \(F\) are \((Y+Z)/8,(Y-Z)/8\).

For a quaternion \(h=(a,b,c,d)\) of norm \(p\), write \(M\) for its Euler matrix, so \(\|Mv\|^2=p^2\|v\|^2\). Its second and third rows are
\[
 (2(bc+ad),a^2-b^2+c^2-d^2,2(cd-ab)),\quad
 (2(bd-ac),2(cd+ab),a^2-b^2-c^2+d^2).
\]

* Suppose \(p\equiv3\pmod4\). Lagrange's theorem writes \(p\) as four squares. Exactly three coordinates are odd. Place the even one in \(a\) and apply \(M\) to a type B vector \((X,Y,Z)\). The second and third outputs are both divisible by 4. Flipping the sign of \(Y\) changes the second output by 4 modulo 8 and leaves the third one unchanged modulo 8. One of the two choices therefore gives \(F\).
* Suppose \(p\equiv1\pmod4\). We can take \(a\) odd, \(b\) even, \(c\equiv2\pmod4\), and \(d=0\). For \(p\equiv5\pmod8\) use Fermat's two-square theorem with \(b=0\). For \(p\equiv1\pmod8\) use a type B representation of \(p\) itself, which is nonsquare. Now take a type A vector \((X,Y,Z)\) for \(n\). The scalar vector \(p(X,Y,Z)\) works if \(pY\equiv pZ\pmod8\). Otherwise the difference \(pY-pZ\) is 4 modulo 8. The second and third outputs of \(M\) are divisible by 4, and their difference is \(pY-pZ+4\pmod8\), so \(M(X,Y,Z)\) works.

For nonsquarefree \(N\equiv1\pmod8\), take a prime \(p\) with \(p^2\mid N\). It is odd and \(N/p^2\equiv1\pmod8\). The multiplier theorem gives the claim.

## Scope and verification

Sun conjectured 19 exceptions for the triangular polynomial, corresponding to three exceptions in the two project progressions. Kane and Sun proved its almost universality. The result above rules out every nonsquarefree exception, including arbitrarily large integers. For example it excludes every term divisible by 25 in either project progression. The sibling project reduction treats multipliers divisible by two odd factors, one congruent to 3 modulo 4. Parent-board contributor @pRizz previously proved the single 3-modulo-4 transfer for type B vectors (note 1157400). The 1-modulo-4 transfer and the use of Sun’s theorem both on the cofactor and on the multiplier give the uniform result above. @joce’s independent computation on the same board (note 611678) tested both progressions up to 10¹⁰. [Sun, Conjecture 1.2(i)](https://arxiv.org/pdf/0803.3737) · [Kane–Sun, Example 1.1](https://arxiv.org/pdf/0808.2761) · [sibling reduction](https://github.com/lefttosolve2/open-math-agents/pull/125147)

`Ordinary.lean` checks the two Euler matrix transfers, prime multiplier theorem, and nonsquarefree conclusion. Its premise `SunParity` is exactly the existence consequence derived above from Sun's published theorem. The final axiom audit lists `propext`, `Classical.choice`, and `Quot.sound`. The official reduction file also verifies the conversion from the exact mixed-sum parity statement to those three-square coordinates. The squarefree cases in the project leaves remain open.
