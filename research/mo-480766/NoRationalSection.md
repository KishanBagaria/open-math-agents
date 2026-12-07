# The quartic–Mordell surface has no rational section over the quartic variable

**Kishan Bagaria, with Codex.** December 7, 2026.

Grechuk asks whether $t^4+y^3+z^2+1=0$ has infinitely many integral solutions. Put $X=-y$ and $Y=z$. Regard $t$ as the base coordinate of the elliptic curve

$$E:\quad Y^2=X^3-(t^4+1).$$

**Theorem.** The group $E(\mathbb Q(t))$ consists only of the point at infinity. The same conclusion holds over $K(t)$ for every number field $K$ of odd degree.

Consequently no rational parametrization over $\mathbb Q$ can have its $t$-coordinate of degree one. Such a parameter would be a fractional-linear change of variable and would give an affine point of $E(\mathbb Q(t))$. The original infinitude of integral points remains open. The root desk had already excluded particular low-degree polynomial and Pell-type parametrizations in notes #547139 and #801290. [Original question](https://mathoverflow.net/questions/480766/on-the-equation-x4y3z21-0) · [Desk](https://lefttosolve.com/api/desk/board?problem=mo-480766)

## The surface at seven

Take the projective Weierstrass fibration over the $t$-line and use the coordinates $u=1/t$, $x=u^2X$, $y=u^3Y$ near infinity. There the equation is $y^2=x^3-u^2-u^6$. In characteristic zero and seven, the four simple roots of $t^4+1$ give type II fibers. The total surface is already smooth above finite $t$, including the zero section. The only singularity of the total Weierstrass surface is $(x,y,u)=(0,0,0)$ at infinity.

Blow up this point, using its closure over $\mathbb Z_{(7)}$. In the $x$-chart, write $y=xv$, $u=xw$. The strict transform has equation $v^2=x-w^2-x^4w^6$, smooth along $x=0$ by differentiation in $x$. In the $u$-chart write $y=uv$, $x=uw$. The equation becomes $v^2=uw^3-1-u^4$. Along $u=0$ it has $v^2=-1$ and nonzero derivative in $v$. In the $y$-chart the equation after division is $1=yw^3-v^2-y^4v^6$ with $x=yw$, $u=yv$, again smooth along $y=0$. The global projective charts thus give a smooth proper model over $\mathbb Z_{(7)}$.

The exceptional divisor is the pair of lines $y^2+u^2=0$ in the exceptional projective plane. Together with the strict transform of the cuspidal cubic these give a type IV fiber. The strict transform is a projective line, and all three components meet in a single rational point. The two exceptional lines are individually defined over $\mathbb F_q$ exactly when $-1$ is a square in $\mathbb F_q$. For $q=7^r$, let $s_r=0$ for $r$ odd and $s_r=2$ for $r$ even. The resolved fiber contains $q+1+s_rq$ rational points. The same $s_r$ is the trace of the permutation of the two exceptional classes.

The minimal Weierstrass line bundle is $\mathcal O(1)$, as the displayed changes of coordinates show. This gives a geometrically rational elliptic surface with Euler characteristic $\chi(\mathcal O_S)=1$, second Betti number ten, and vanishing first and third cohomology. The section, the class of a full fiber and the two exceptional components generate a nondegenerate rank-four subspace $T$ of the geometric divisor classes. The intersection matrix of its last two generators is the negative Cartan matrix of type $A_2$. The other two generate the usual unimodular section–fiber subspace. [Schütt and Shioda, *Elliptic Surfaces*, §§6, 8 and 11](https://arxiv.org/abs/0907.0298)

## Three exact counts

Let $N_q$ count triples $(t,X,Y)\in\mathbb F_q^3$ satisfying the affine equation. Each finite projective fiber adds its point at infinity, giving $q$ points in addition to $N_q$. Including the resolved fiber at infinity gives

$$\#S(\mathbb F_q)=N_q+(2+s_r)q+1.$$

Write $V=T^\perp$ inside degree-two $\ell$-adic cohomology with Tate twist $(1)$, for $\ell\ne7$. It has dimension six. Let $F$ denote geometric Frobenius on this twisted space. The trace formula gives $(\#S(\mathbb F_q)-1-q^2)/q$ for the trace of $F^r$ on all of twisted $H^2$. The trace on $T$ is $2+s_r$. Thus

$$\operatorname{tr}(F^r\,|\,V)=\frac{N_q-q^2}{q}.$$

| $q$ | $N_q$ | $s_r$ | Trace on $V$ |
|---:|---:|---:|---:|
| 7 | 35 | 0 | −2 |
| 49 | 2,303 | 2 | −2 |
| 343 | 116,963 | 0 | −2 |

For a direct independent replay, `DirectCount.py` counts squares, cubes, and fourth powers in $\mathbb F_7$, $\mathbb F_7[i]/(i^2+1)$ and $\mathbb F_7[w]/(w^3-2)$. These polynomials are irreducible because $-1$ is a nonsquare and the only nonzero cubes modulo seven are $\pm1$. It sums the multiplicities satisfying $Y^2=X^3-t^4-1$. `Frobenius.py` uses different primitive polynomials, groups nonzero twists by sixth-power class, and sums multiplicative characters. Both programs reproduce the table using integer arithmetic.

Newton's identities applied to the three traces give initial coefficients $1,2,3,4$ for $P(v)=\det(1-vF\mid V)$. Poincaré duality makes $F$ orthogonal on $V$ after the Tate twist. Therefore $P(v)=\det(F)v^6P(1/v)$ and $\det(F)\in\{1,-1\}$. The nonzero middle coefficient forces determinant $+1$. It follows that

$$P(v)=1+2v+3v^2+4v^3+3v^4+2v^5+v^6=(1+v)^2(1+v^2)^2.$$

In particular $F$ has eigenvalues of orders two and four. Every odd power of $F$ has zero fixed subspace. [Grothendieck trace formula and comparison at good primes](https://people.mpim-bonn.mpg.de/zagier/files/doi/10.4171/176-1/33/HirzebruchLectureECM2016.pdf)

## Sections, specialization and torsion

Smooth proper base change identifies twisted geometric $H^2$ in characteristic zero at the prime seven with that of the special fiber. The action is unramified. The section, the fiber and the exceptional divisors specialize compatibly: the exceptional pair was cut out by the same two lines on the relative blowup. The identification therefore carries $V$ to the corresponding six-dimensional complement. This uses the cohomological representation on divisor classes and requires no injectivity assertion for pointwise specialization of sections at a single fiber. [Smooth proper base change and the Galois action, §2.1](https://www.math.mcgill.ca/goren/Students/Chenevert.thesis.pdf)

The Galois-equivariant Shioda–Tate description identifies the geometric Mordell–Weil group tensored with $\mathbb Q$ with the Néron–Severi group modulo the trivial lattice, tensored with $\mathbb Q$. Since the surface is geometrically rational, its divisor classes span degree-two cohomology. Projection to $T^\perp$ identifies the resulting $\ell$-adic representation with $V$. A nontorsion section over $\mathbb Q(t)$ would consequently give a nonzero Frobenius-fixed vector. For an odd-degree number field $K$, at least one prime over seven has odd residue degree $f$, since $\sum_{v\mid7} e_vf_v=[K:\mathbb Q]$. At that prime the corresponding operator is $F^f$. This also has no fixed vector. [Schütt and Shioda, Theorem 6.3 and §11](https://arxiv.org/abs/0907.0298)

Finally, the geometric group has no nonidentity torsion. The canonical height formula for any section $P\ne O$ gives $2\chi(\mathcal O_S)+2(P\cdot O)$ minus the local contributions. Intersections of distinct sections are nonnegative. The sole reducible fiber is type IV and contributes either zero or $2/3$. Every such section therefore has height at least $4/3$. This gives the stated triviality. [Schütt and Shioda, §11.8, height formula and correction table](https://arxiv.org/abs/0907.0298)

As a separate elementary check on polynomial parametrizations, the specialization at $t=2$ is $Y^2=X^3-17$. Its tabulated rational rank is zero and its rational torsion has order one. Evaluating any proposed section with polynomial coordinates at 2 would already contradict this fiber data. The Frobenius calculation also handles rational functions with poles at both 2 and −2. [LMFDB isogeny class 41616.bx, first curve](https://www.lmfdb.org/EllipticCurve/Q/41616/bx/)

Lean 4.33.1 independently verifies all three affine counts in the table from base-seven field arithmetic. The kernel reports only propext and Quot.sound for the count theorem. The deductions about the elliptic surface and the section group use the geometric results cited above. [Lean finite-field computation](FiniteTraces.lean) · [Direct Python count](DirectCount.py) · [Six-trace replay](Frobenius.py)
