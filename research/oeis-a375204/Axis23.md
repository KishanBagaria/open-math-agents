# The mod-23 nonsquare cases of the least-coordinate problem for three squares

For a representable positive integer $n$, let $m(n)$ be the least absolute coordinate among all integral representations $n=x^2+y^2+z^2$.

**Theorem.** Suppose $n$ is a quadratic nonresidue modulo $23$. Then $6m(n)^2>n$ holds precisely for
$$
n=22\cdot4^j\quad\text{or}\quad n=43\cdot4^j,\qquad j\ge0.
$$
The complete proof is verified by Lean 4.33.1 using only propositional extensionality, classical choice and quotient soundness. The Lean kernel checks the finite inequality certificates, the rigidity argument and both directions of the classification. [Full single-file Lean proof](proofs/oeis-a375204.R2.H1.R1.H3.lean) The remainder of the proof explains how a modulo-$23^2$ result forces an exact classification over the integers. [OEIS A375204](https://oeis.org/A375204) · [Original least-coordinate question](https://math.stackexchange.com/questions/4985056/large-smallest-square-in-a-sum-of-three-squares)

## The finite calculation

Assume $m=m(n)$ and $n<6m^2$. Then $m>0$. For **every** representation arrange its absolute coordinates as $a\le b\le c$. On dividing by the fixed global minimum $m$, the resulting real vector $X$ satisfies
$$
X_1\ge1,\qquad X_2\ge X_1,\qquad X_3\ge X_2,\qquad \|X\|^2<6.
$$
The first coordinate need not equal one.

For every integer quaternion of norm $p=23$, form the numerator $R$ of its orthogonal rotation, whose denominator is $p$. Allow all signed input permutations. Signed output permutations preserve both integrality and absolute-coordinate bounds, so the code chooses one representative for sets of output rows up to sign and permutation. It checks $RR^t=p^2I$ for all 24 resulting matrices. If $R(a,b,c)^t\equiv0\bmod p$, the image is integral and represents $n$; global minimality therefore requires $|rX|\ge p$ for every row $r$ of $R$. A second available move supplies the corresponding requirement with a row of $BR$ and denominator $p^2$.

The [standalone Python certificate](Axis23Certificate.py) enumerates the projective residue of $(a,b,c)$, normalized by its first coordinate nonzero modulo $p$. It tests $(1,u,v)$, $(0,1,v)$ and $(0,0,1)$, so zeros in the first two coordinates are included. There are 276 projective vectors of nonsquare norm. Partition the three-dimensional polyhedron by the two possibilities $rX\ge d$ or $-rX\ge d$ for each row of denominator $d$. On each resulting closed polyhedron the code tests whether any point has squared norm strictly less than six. Its nearest point to the origin lies in the relative interior of a face and is the orthogonal projection of the origin onto the affine span of that face. Up to three linearly independent tight constraints define that span. The origin itself fails $X_1\ge1$. The script enumerates one, two and three tight planes, computes their projections by integer cross products and determinants, checks every inequality, and compares squared norm to six by cross-multiplication. All ties between coordinates and all equality faces of the strips are retained.

After one move the only surviving residues are $(1,1,17)$ and $(1,13,13)$. Each has $23^2$ normalized lifts modulo 529. Which next moves are integral depends only on that lift. For the second step the program may omit rows divisible by 23, a relaxation that retains all possible counterexamples. Of the 529 lifts per residue only $(1,1,178)$ and $(1,266,266)$ respectively survive. They are unit multiples modulo 529 of the rational axes
$$
v_B=(3,3,5),\qquad v_A=(2,3,3).
$$
Consequently, without ordering or positivity restrictions, **every** integral representation of a bad $n$ is a unit multiple modulo 529 of some signed permutation of one of these axes.

A second check replays all 1,334 residue cases from a compact certificate. Every excluded branch supplies nonnegative integer multipliers of inequalities already established on that branch. For 3,885 branches their sum contradicts the norm bound by Cauchy–Schwarz. The remaining branch gives a positive lower bound for the zero linear form. The replay verifies the multipliers and the eligibility of each rotation directly. Run `python3 replay_dual23.py` in the directory containing the linked files. [Replay script](replay_dual23.py) · [Compressed certificate](axis23-dag.json.gz) · [Certificate generator](dual_dag23.py)

## Propagation along one axis

Fix any representation $x$ and use signed permutations to arrange $x\equiv\lambda v\bmod529$ with $v=v_A$ or $v_B$ and $\lambda$ a unit. Take $T=M/23$ with the corresponding numerator
$$
M_A=\begin{pmatrix}-13&6&18\\18&-3&14\\6&22&-3\end{pmatrix},
\qquad
M_B=\begin{pmatrix}6&-13&18\\22&6&-3\\-3&18&14\end{pmatrix}.
$$
Both are orthogonal after division by 23, and fix their indicated axes. Thus $Tx$ and $T^{-1}x$ are integral since $x\equiv\lambda v\bmod23$. They preserve both $v\cdot x$ and $x\cdot x$. If either image aligns to $\mu w$ modulo 529, with $\mu$ a unit and $w$ one of the 48 signed permuted axes, eliminating $\lambda,\mu$ from the two preserved quantities gives
$$
(v\cdot w)^2\equiv(v\cdot v)(w\cdot w)\pmod {529}.
$$
The certificate checks the 48 possibilities for each $v$; only $w=v$ or $w=-v$ satisfies the congruence. The finite classification therefore applies repeatedly, keeping the same axis and giving integral $T^j x$ for every $j\in\mathbb Z$.

Let $D=v\cdot v$ and $Y_j=D T^j x-(v\cdot x)v$. These integer vectors are perpendicular to $v$. The displayed matrices satisfy
$$
D(M+M^t-cI)=(46-c)vv^t
$$
with $c=-42$ for $v_A$ and $c=3$ for $v_B$. It follows that $23(Y_{j+1}+Y_{j-1})=cY_j$. As $23\nmid c$, all $Y_j$ are divisible by 23. Induction simultaneously at all integer indices shows divisibility by $23^s$ for all $s$. Thus $Y_0=0$ and $x$ is proportional to $v$. The coordinates of $v$ are coprime, so the scalar is an integer. This holds for every representation of $n$.

## Removing odd factors of the scale

The two possible norms are $22t^2$ and $43t^2$. For positive integer scales neither is of the other type, since the exponents of 43 have opposite parity. Thus all representations of a fixed bad $n$ are signed permutations of the same integer multiple $tv$, taking $t>0$. In particular every coordinate is divisible by $t$.

Suppose an odd prime $q$ divides $t$. By Lagrange's four-square theorem write $q=a^2+b^2+c^2+d^2$ with $a,c>0$, possible by reordering since a prime is not a square. A quaternion rotation numerator $R$ of denominator $q$ has the entry $w=2(ac+bd)$. This entry is positive and $w\le q$ by $(a-c)^2+(b-d)^2\ge0$. It is even, so $w<q$. Some entry of $v$ is nonzero modulo $q$. Permute it into the input column of $w$ and flip its sign, producing two signed permutations $v_1,v_2$. The corresponding row of $R(v_1-v_2)$ is $\pm2w$ times that entry, nonzero modulo $q$. Hence at least one $Rv_i$ has a coordinate not divisible by $q$. The integral vector $(t/q)Rv_i$ represents $n$ and has a coordinate not divisible by $t$, a contradiction. It follows that $t$ is a power of two.

Finally, the only unordered nonnegative triples of norms 22 and 43 are $(2,3,3)$ and $(3,3,5)$ respectively, as direct enumeration of squares up to 43 shows. Their smallest coordinates give $6\cdot2^2>22$ and $6\cdot3^2>43$. Squares are 0 or 1 modulo 4, so every representation of $4n$ has all coordinates even and $m(4n)=2m(n)$. Both base integers are nonsquares modulo 23, and multiplication by 4 preserves their square classes. This proves the converse and completes the classification.

The mathematics above concerns representable inputs. Under the project's convention of a zero minimum at unrepresentable inputs, those inputs satisfy $6m(n)^2\le n$ immediately. The companion code verifies the finite polyhedral and modular classifications. The Lean companions prove the odd-prime scaling obstruction, the distinction between the two square classes and the exact least coordinates on both exceptional families. The full Lean file independently checks all three finite tables and the divisibility argument using the kernel. The Python programs provide a separate reproducible calculation. [Odd-prime scaling](Axes.lean) · [Exact exceptional families](AxisBases.lean)


## Coverage of the known congruence families

The modulus-3, modulus-5 and nine-descent conditions cover a set of natural density $3/4$. They depend only on the residue modulo 5 and on congruences modulo powers of 3. Adding nonsquare classes modulo 7 leaves a complementary density $(1/4)(4/7)=1/7$. Modulo 23, eleven classes are nonsquares and twelve are zero or squares. The Chinese remainder theorem gives the remaining density $(1/7)(12/23)=12/161$. The use of unbounded powers of 3 is justified by truncating the nine-descent at $J$ and bounding the tail by the density $9^{-J}$ of multiples of $9^J$. The exceptional sequences $3\cdot4^j$, $22\cdot4^j$ and $43\cdot4^j$ have density zero. Thus the combined results prove $6m(n)^2\le n$ on a family of natural density $149/161$. The full set of inputs satisfying the bound may be larger. [Modulo-seven proof](SevenClasses.md) · [Modulo-three and modulo-five proofs](ThreeSquares.md)
