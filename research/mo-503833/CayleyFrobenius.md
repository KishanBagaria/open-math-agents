# A finite-field proof for the Cayley polynomial

Kishan Bagaria, with Codex. December 7, 2026.

Let `W > 1` be coprime to 3. Assume that −3 has multiplicative order `W−1` modulo `W`. Over the algebraic closure of the field with three elements, choose `i²=−1`. There is an irreducible polynomial `B_W` over the field with three elements such that

$$2i B_W(X)=(X+i)^W-(X-i)^W.$$

The proof works directly with the multiplicative order and never uses primality of $W$ as a separate hypothesis. Its application to the period polynomial takes $W=(2^p+1)/3$. The signed Frobenius action in characteristic three underlies the earlier desk calculation of @zhoubobby. The accompanying Lean file proves the complete finite-field hypothesis of the precision-nine reduction. [Project reduction](https://github.com/lefttosolve2/open-math-agents/pull/219330/commits/b14c84c0538e2afb14275b04ff747b026ca41c62) · [Precision-nine theorem](https://github.com/KishanBagaria/open-math-agents/blob/cf1cada8c70e4756c0137f73f3679f8bad774595/research/mo-503833/PrecisionNine.md)

## Constructing the polynomial

Start with $A_0=1$, $B_0=0$, and form

$$A_{j+1}=XA_j-B_j,\qquad B_{j+1}=A_j+XB_j.$$

Induction gives $(X\pm i)^j=A_j\pm iB_j$. This constructs $B_W$ in the prime field and gives the displayed formula. The two powers are monic of degree $W$, so $\deg B_W<W$. Evaluating the difference at $X=i$ gives $(2i)^W\ne0$, so $B_W$ is nonzero.

## Bounding the degree of one root

Choose a primitive $W$th root $z$ in the algebraic closure. Put $a=i(z+1)/(z-1)$ and $L(b)=(b+i)/(b-i)$. Then $a-i=2i/(z-1)\ne0$ and $L(a)=z$. Since $z^W=1$, we have $B_W(a)=0$.

Cubing sends $i$ to $-i$. Thus $L(b^3)=L(b)^{-3}$, and iteration gives $L(a^{3^j})=z^{(-3)^j}$. Let $n$ be the degree of the minimal polynomial of $a$ over the prime field. Its simple extension has $3^n$ elements, so $a^{3^n}=a$. Consequently $z^{(-3)^n}=z$, whence $(-3)^n\equiv1\pmod W$. This proves $W-1\mid n$.

The minimal polynomial divides $B_W$. Its positive degree is at least $W-1$, while $\deg B_W<W$. The two polynomials therefore differ by a nonzero scalar, proving irreducibility and exact degree $W-1$.

The 172-line Lean file checks this argument in the original reduction's finite-field conventions. Both its general theorem and the official child theorem use the standard axioms `propext`, `Classical.choice`, and `Quot.sound`.
