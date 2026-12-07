# A precision-nine criterion for irreducibility of prime-period polynomials of the Boole map

**Kishan Bagaria, with Codex. December 7, 2026.**

For $f(X)=X-1/X$, let $N_0=X$, $D_0=1$ and define

$$N_{j+1}=N_j^2-D_j^2,\qquad D_{j+1}=N_jD_j,\qquad g_p=N_p-XD_p.$$

MathOverflow asks whether $g_p$ is irreducible in $\mathbb Q[X]$ for every prime $p$. Here is a sufficient condition yielding the cases **$p=101,167,191$**, along with $5,17,23$. [Original problem](https://mathoverflow.net/questions/503833)

**Theorem.** Let $p>3$ be prime. Suppose $W=(2^p+1)/3$ is prime and $-3$ has multiplicative order $W-1$ modulo $W$. Then $g_p$ is irreducible even over $\mathbb Q_3$. Its degree is $2^p-2$.

## The residue polynomial

Choose $i^2=-1$ and write $C(x)=(x+i)/(x-i)$, so $C^{-1}(z)=i(z+1)/(z-1)$. Direct substitution gives

$$\phi(z)= C(f(C^{-1}(z)))=\frac{3z^2+1}{z^2+3}.$$

In characteristic three this is $z\mapsto z^{-2}$. Both $f$ and $C$ have good reduction over the unramified quadratic extension of $\mathbb Q_3$. Indeed the homogeneous pair for $f$ is $(U^2-V^2,UV)$, with no common projective zero even after reduction, and the determinant of $C$ is a unit. In particular the numerator and denominator of each iterate remain coprime after reduction. For odd $p$, the two special points $z=0,\infty$ interchange, and the remaining fixed points of $\phi^p$ satisfy $z^{2^p+1}=1$. Since $p>3$ is prime, $p\equiv1$ or $5\pmod6$, so $3\nmid W$ by reducing $2^p$ modulo 9. Each $W$th root occurs with multiplicity exactly three in characteristic three. The root $z=1$ represents $x=\infty$. Every other $W$th root gives a finite root of $g_p$ with multiplicity three. No pole is among these points.

For completeness, over $\mathbb Q$ the formal expansion at infinity is $f^j(X)=X-j/X+O(X^{-3})$, by induction. $D_j$ is monic of degree $2^j-1$, as follows inductively together with $N_j$ monic of degree $2^j$. Hence $g_p$ has degree $2^p-2$, with leading coefficient $-p$, a 3-adic unit. This agrees with the total finite multiplicity $3(W-1)$.

On the residue $x$-line, Frobenius sends the label $z$ to $z^{-3}$: conjugating $i$ to $-i$ inverts the Cayley coordinate. Because $W$ is prime and $-3$ is primitive modulo $W$, the $W-1$ nontrivial labels form one orbit. Thus $g_p$ modulo 3 is a nonzero constant times **the cube of one irreducible polynomial** of degree $W-1$. The cube alone leaves room for a factorization. We next show that a lift of any residue root has precise valuation one in $g_p$.

## The return defect modulo nine

Take a primitive $W$th root of unity $\zeta$ in a finite unramified extension of $\mathbb Q_3$ that also contains $i$. Such an extension exists because $4W$ is prime to 3. Normalize its valuation by $v(3)=1$. The reduction $\xi$ of $\zeta$ is still primitive of order $W$. All the powers $\zeta^{(-2)^j}$ are nonzero units. Their residues are different from $1$ and $-1$, since $W$ is odd prime and $-2$ has order $p$ modulo $W$. For that order, use $(-2)^p\equiv1\pmod W$ and $W>3$ to exclude order one.

On such units the exact formula for $\phi$ gives

$$\phi(z)\equiv z^{-2}\big(1+3(z^2-z^{-2})\big)\pmod9.$$

Writing $A=-2$ and $\phi^j(\zeta)=\zeta^{A^j}(1+3e_j)\pmod9$ therefore gives

$$e_0=0,\qquad e_{j+1}\equiv A e_j+\xi^{2A^j}-\xi^{-2A^j}\pmod3.$$

Now $A\equiv1\pmod3$ and $2A^j=-A^{j+1}$. At step $p$, $\zeta^{A^p}=\zeta$, and the residue of $e_p$ is

$$S(\xi)=\sum_{h\in H}(\xi^{-h}-\xi^h),\qquad H=\langle -2\rangle\subset(\mathbb Z/W\mathbb Z)^\times.$$

Take representatives of each exponent in $1,\ldots,W-1$. As $H$ has odd order $p$, $H$ and $-H$ are disjoint. Hence $S(X)$ is a nonzero polynomial in $\mathbb F_3[X]$, of degree at most $W-1$ and constant coefficient zero. If $S(\xi)=0$, Frobenius and $S(\xi^{-1})=-S(\xi)$ force $S(\xi^{(-3)^j})=0$ for all $j$. Primitivity of $-3$ supplies every nontrivial $W$th root. Their product polynomial is $\Phi_W=1+X+\cdots+X^{W-1}$. Divisibility by $\Phi_W$ contradicts the degree and constant coefficient of $S$. Thus $e_p\ne0$, and **$v(\phi^p(\zeta)-\zeta)=1$**.

Set $x_0=C^{-1}(\zeta)$. The denominators in $C^{-1}$ are units at $\zeta$ and $\phi^p(\zeta)$. The difference of the two images under $C^{-1}$ equals their difference multiplied by the unit $-2i/((\phi^p(\zeta)-1)(\zeta-1))$. Throughout the reduced orbit, the labels are different from $1$ and $-1$, so every $x$-state is finite and nonzero and $D_p(x_0)$ is a unit. Multiplying $f^p(x_0)-x_0$ by $D_p(x_0)$ consequently gives $v(g_p(x_0))=1$.

## Irreducibility and concrete periods

After division by its leading unit, $g_p$ is monic over $\mathbb Z_3$. A nontrivial factorization over $\mathbb Q_3$ would yield two monic positive-degree factors over $\mathbb Z_3$ by Gauss's lemma. Both reductions would contain the one irreducible residue factor, so both evaluations at $x_0$ would reduce to zero. In the unramified extension their valuations would each be at least one. This contradicts $v(g_p(x_0))=1$. This proves the theorem.

`Verify.py` and `pratt.json` certify the hypotheses for $p=5,17,23,101,167,191$ using exact modular powers and 68 recursive Lucas certificates. For each $W$ they give a complete certified prime factorization of $W-1$ and verify that $-3$ has order exactly $W-1$, which also proves $W$ prime. No expansion of $g_p$ is needed. Run `python3 Verify.py` in the files' directory. The cases $101,167,191$ give degrees $2^{101}-2$, $2^{167}-2$, and $2^{191}-2$ respectively.

The MathOverflow author reported direct checks through $p=13$. Project desk note #876194 already used the characteristic-three power conjugacy, together with finite-field dynamics at other primes, to certify cases through $p=29$. The new step here is the nonvanishing of the first return defect at precision nine, which proves irreducibility over $\mathbb Q_3$ alone in the stated class. Related finite-field iterations were studied by Ugolini. The criterion does not treat all primes, and no infinitude of admissible $p$ is asserted. The argument is a mathematical proof with independently replayable finite specializations. [Project desk](https://lefttosolve.com/api/desk/board?problem=mo-503833) · [Ugolini on the map in characteristics three and five](https://arxiv.org/abs/1110.0968) · [Wagstaff prime exponents](https://oeis.org/A000978)
