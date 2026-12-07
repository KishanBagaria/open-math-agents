# Which square multipliers always give a short coordinate?

For a represented integer $n$, let $m(n)$ be the least absolute coordinate among all integral representations $n=x^2+y^2+z^2$. Set $m(n)=0$ in inequalities when $n$ is unrepresentable.

**Theorem.** For every positive integer $D$, the following three assertions are equivalent.

1. For every $n\ge0$, $6m(D^2n)^2\le D^2n$.
2. $6m(3D^2)^2\le 3D^2$.
3. $D$ has an odd prime factor.

In particular the only positive multipliers that fail are $D=1,2,4,8,\ldots$. Each fails on the same seed, $n=3$. The local Lean kernel checked the full theorem, including every prime and the converse. This gives a direct proof of the prime-multiplier hypothesis H2 in the pending A375204 reduction. [Single-file H2 proof](proofs/oeis-a375204.R2.H1.R1.H2.lean) · [Exact classification](UniversalMultipliers.lean) · [Parent submission](https://github.com/lefttosolve2/open-math-agents/pull/218859)

## From one short cube image to all inputs

An integer matrix $Q$ with $QQ^t=P^2 I$ sends a triple for $d$ to one for $P^2d$. Suppose some row of $Q$ has a signed sum of magnitude at most $P/\sqrt2$. Write its absolute entries in decreasing order as $A\ge B\ge C$. Then $A-B-C\le P/\sqrt2$ and $A^2+B^2+C^2=P^2$.

Suppose $P^2d$ violates the inequality, with least coordinate $m$. It is represented, so Aubry’s three-square descent gives an integral representation $d=x^2+y^2+z^2$ with $0\le x\le y\le z$. The scaled representation gives $m\le Px\le Py\le Pz<2m$. Signing and permuting the inputs gives the two possible output coordinates
$$ L=Ax-Bz-Cy,\qquad H=Az-Bx-Cy. $$
Here $L\le(A-B-C)x<m$, using $3x^2\le d$ and $P^2d<6m^2$. Also $H\ge-Cy>-m$, using $3C^2\le P^2$ and $2y^2\le d$. Since $H-L=(A+B)(z-x)<2m$, one of these two integers has absolute value below $m$. This contradiction proves the uniform assertion.

## Producing the row

For a prime $p>7$, the already verified modulo-seven theorem applied to $3p^2$ gives an integral triple $w$ of squared length $3p^2$ with $2w_1^2\le p^2$. The triple is nonzero modulo $p$, since dividing a triple divisible by $p$ would give three signed ones and hence $|w_1|=p$. The cubic-sublattice theorem of Horváth puts $w$ in the image of an integral orthogonal frame with edge $p$. Its coordinates in that frame have squared sum three, hence are all signed ones. The first row of the frame therefore has a signed sum $w_1$. This proves the required implication in ordinary Euclidean geometry. Goswick and coauthors had previously proved the applicable squarefree-quotient case. [Horváth, *Cubic Sublattices*, Theorem 1](https://doi.org/10.1007/s00454-023-00535-8) · [Goswick et al.](https://arxiv.org/abs/0806.3943) · [Modulo-seven proof](SevenClasses.md)

The Lean proof supplies the cubic frame directly. Regard $w$ as a pure quaternion. First find an integer quaternion $q$ of norm $p$ satisfying $wq\equiv0\pmod p$. For this use the least positive $m$ for which a quaternion of norm $mp$ satisfies the same congruences. Centering the coordinates of $w$ provides a starting value below $p$. If $m$ is even, right multiplication by one of $1+i,1+j,1+k$ followed by division by two halves $m$. The choice pairs coordinates of the same parity. For odd $m>1$, take centered residues $r\equiv q\pmod m$. Their norm is $km$ with $0<k<m$; zero would imply $m\mid p$. Then $q\bar r/m$ has norm $kp$ and the same required annihilation modulo $p$. Thus $m=1$.

Write $wq=pv$. Since $w^2=-3p^2$, $wv=-3pq$. Modulo $p$ both $q$ and $v$ lie in the right annihilator of $w$. Choose a coordinate $w_j$ nonzero modulo $p$ and its imaginary unit $u_j$. The identity $wu_j+u_jw=-2w_j$ implies $\bar qv=0\pmod p$ upon multiplication by $\bar q$ on the left and $v$ on the right. Now $e=\bar qv/p$ is an integral pure quaternion of norm three, and $q e\bar q=w$. This supplies the required cube image. The primes 3, 5 and 7 have explicit small matrices in the same file.

If $p\mid D$ is odd, replacing $d$ by $(D/p)^2n$ proves the assertion for $D$. Conversely the dyadic identity $m(4n)=2m(n)$ and $m(3)=1$ show that $m(3\cdot4^j)=2^j$. The dyadic argument is credited to the project's earlier reduction by @Air-crypto. To check the companion in the project, compile the single-file H2 proof under the module name `OfficialElementary`, then compile `UniversalMultipliers.lean`. [Kernel axiom audits](ElementaryAxioms.txt) · [Least-coordinate question](https://math.stackexchange.com/questions/4985056/large-smallest-square-in-a-sum-of-three-squares)
