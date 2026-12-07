# The optimal three-square bound on integers with an odd square factor

For a nonnegative integer $n$, let $m(n)$ be the least absolute coordinate among all integer triples of squared length $n$. For an unrepresented integer set $m(n)=0$, following the project statement after applying `Int.toNat`.

**Theorem.** If $n$ is divisible by the square of an odd prime, then
$$507m(n)^2\le25n.$$
For positive $n$ equality holds exactly at $n=507\cdot4^j$ with $j\ge0$. In particular $507/25$ is the best possible real coefficient $C$ in $C m(n)^2\le n$ on this family. The squarefree part of the original problem is still open. [Original question](https://math.stackexchange.com/questions/4985056/large-smallest-square-in-a-sum-of-three-squares) · [OEIS A375204](https://oeis.org/A375204)

Write $n=p^2d$ with $p$ an odd prime. It suffices to handle $d>0$ and represented $n$. Dividing a representation by $p$ gives a rational three-square representation of $d$. Aubry's descent supplies an integral one. [Lean descent](Aubry.lean) · [Clark, Euclidean quadratic forms](https://arxiv.org/abs/1208.0974)

## A positive spherical average for large primes

Set $c=25/507$, $f(t)=(c-t^2)(1-t^2)^{25}$. Expand $f=\sum_{j=0}^{52}a_jP_j$ in the Legendre polynomials normalized by $P_j(1)=1$. All odd coefficients vanish. With $S=\sum_{j>0}|a_j|$, the three-term recurrence and exact rational arithmetic give
$$
a_0=\frac{115123265474658304}{21654468710628816699},\qquad
\frac{4S^2}{a_0^2}=
\frac{204036591268559653962565484940100}{58485031169817253444654695121}<3489.
$$
The certificate verifies the polynomial identity, coefficients, and inequality. [Lean polynomial certificate](sharp/LegendreSharp.lean) · [Independent rational replay](sharp/VerifySharp.py)

For $v\in S^2$ and even $j$, put $F_j(v)=\sum_{i=1}^3P_j(v_i)$. This spherical harmonic of degree $j$ is invariant under conjugation by Hurwitz units, which act by signed permutations of the three coordinates. Normalize surface area to one. The spherical harmonic addition theorem gives $\|P_j(v_i)\|_2=1/\sqrt{2j+1}$ and the norm of point evaluation on the degree-$j$ space is $\sqrt{2j+1}$. In particular $\|F_j\|_2\le3/\sqrt{2j+1}$. [Addition theorem, DLMF 14.30.9](https://dlmf.nist.gov/14.30.E9)

For each odd prime $p$, take one representative $\gamma$ of each left Hurwitz-unit orbit of quaternions of norm $p$. The $p+1$ rotations are $R_\gamma v=\gamma v\bar\gamma/p$. On unit-invariant functions let $A_p$ average their values at these points. On each invariant harmonic space of positive degree its operator norm is at most $2\sqrt p/(p+1)$. This uses self-adjointness of the unramified Hecke operator, the quaternionic correspondence with holomorphic cusp forms, and Deligne's bound. The operator preserves harmonic degree. Combining its norm with the evaluation bound gives $|A_p F_j(v)|\le 6\sqrt p/(p+1)$ for each positive even $j$, at **every** $v$. This estimate is for the sum of the three zonal harmonics. [Hecke normalization in the Hurwitz order](Normalization.md) · [Sanchez Garza, §§1 and 2.1](https://arxiv.org/html/2509.24874v2#S2.SS1) · [Deligne](https://www.numdam.org/item/PMIHES_1974__43__273_0/)

Thus for $F(v)=\sum_i f(v_i)$ and $p\ge3489$,
$$
 A_p F(v)\ge 3\left(a_0-\frac{2\sqrt p}{p+1}S\right)>0 .
$$
At least one neighbor has a coordinate $t$ with $f(t)>0$, so $t^2<c$. Apply this to $v=u/\sqrt d$ for an integer triple $u$ of squared length $d$. The pure Hurwitz quaternion $\gamma u\bar\gamma$ has real part zero, hence all of its coordinates are integers. Its norm is $p^2d$ and its corresponding coordinate has square strictly less than $cn$. This proves a strict inequality throughout the large-prime range. [Integral quaternion action](IntegralRotation.lean)

## A finite cover for every starting direction

For every odd prime $p\le4000$ we use finitely many integer matrices $A$ satisfying $A^tA=p^2 I$. Take a sorted nonnegative representation $u=(x,y,z)$ of $d$ and put $m=m(p^2d)$. For $m>0$ let $X=pu/m$. The scaled representation gives $1\le X_1\le X_2\le X_3$. The first coordinate of $Au$ has absolute value at least $m$, so each first row $r$ imposes $|r\cdot X|\ge p$. We show $25\|X\|^2\ge507$, which gives the result.

The certificate for each prime is a binary tree. At an internal node the two possible inequalities are $r\cdot X\ge p$ and $-r\cdot X\ge p$. At a leaf the specified nonnegative integer combination of inequalities on that path gives $U\cdot X\ge B>0$, where $25 B^2\ge507\|U\|^2$. Cauchy–Schwarz gives the claimed lower bound. If $U=0$ that path is impossible. The 549 certificates have 715 internal nodes and 1,264 leaves in all. No prime needs more than three internal nodes. Each Gram identity, branch and terminal inequality replays exactly. The finite and analytic ranges overlap. [Certificates](sharp/rows.jsonl) · [Independent verifier](sharp/VerifySharp.py) · [Finite Lean inequality for the sequence](sharp/SharpBound.lean)

## Why equality forces a power of four times 507

If $507m(n)^2=25n$ with $n>0$, coprimality forces $m(n)=5t$ and $n=507t^2$ for a positive integer $t$. Use $p=13$, so $d=3t^2$, and start with *any* sorted nonnegative representation of $d$. The norm-13 quaternion $(1,2,2,2)$ supplies the row $r=(12,-3,-4)$ after permuting and signing coordinates. For the normalized $X$, $\|X\|^2=507/25$.

* If $-r\cdot X\ge13$, adding $13X_1\ge13$ gives $(1,3,4)\cdot X\ge26$. This is impossible since $25\cdot26^2-507(1^2+3^2+4^2)=3718>0$.
* If $r\cdot X\ge13$, add $3r\cdot X\ge39$, $31(X_2-X_1)\ge0$ and $17(X_3-X_2)\ge0$. This gives $5(X_1+X_2+X_3)\ge39$. Cauchy–Schwarz gives the reverse inequality at this norm. Equality forces $X_1=X_2=X_3$.

Consequently every sorted representation of $3t^2$ is $(t,t,t)$. If $t$ had an odd prime factor, the elementary multiplier theorem would give $6m(3t^2)^2\le3t^2$, contradicting $m(3t^2)=t$. Thus $t=2^j$. Conversely the sorted representations of 507 are exactly $(5,11,19)$, $(7,13,17)$ and $(13,13,13)$, as direct enumeration up to $\lfloor\sqrt{507}\rfloor=22$ verifies. Hence $m(507)=5$. Squares modulo four force every coordinate in a representation of $4n$ to be even, so $m(4n)=2m(n)$ and all $507\cdot4^j$ attain equality. [Elementary multiplier theorem](ElementaryMultipliers.md) · [Lean check at 507](sharp/Sharp.lean) · [Full Lean equality classification for every positive integer](sharp/SharpEquality.lean)

## Verification

Run `python3 sharp/VerifySharp.py` to check every Gram matrix used by the certificates, their branches and leaves, prime coverage, the Legendre coefficients, and the representations of 507. All arithmetic in this replay is exact.

The formal sources use Lean 4.33.1 with the project's Mathlib. Compile the [single-file elementary proof](proofs/oeis-a375204.R2.H1.R1.H2.lean) as module `OfficialElementary` against its [parent reduction](reductions/oeis-a375204.R2.H1.R1.lean). In `sharp/`, compile `FiniteSharpCover`, `SharpTransfer` and `SharpBound` in that order. Separately compile `LegendreSharp`, `Moment` and `GroupedMoment` to verify that the 26 positive even-degree aggregate moment inequalities imply a short coordinate. [Three-axis moment implication](sharp/GroupedMoment.lean) For the equality classification compile [UniversalMultipliers](UniversalMultipliers.lean), then `Sharp` and `SharpEquality`. [Kernel axiom audits](sharp/Axioms.txt)

The spectral norm of the Hecke operator and the spherical addition theorem enter the large-prime proof through the cited literature.
