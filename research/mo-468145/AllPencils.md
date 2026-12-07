# The point count for four Manin matrices of size three

Let $K=\mathbf F_q$. For ordered $3\times3$ matrices $A,B,C,D$ over $K$, consider
$$[A,C]=[B,D]=0,\qquad [A,D]+[B,C]=0.$$
The number of quadruples is
$$
q^{21}+2q^{20}+2q^{19}+5q^{18}+q^{17}-4q^{16}-9q^{15}
-6q^{14}+3q^{13}+5q^{12}+3q^{11}-q^{10}-q^9.
$$
This answers the size-three case of Chervov's polynomial-count question over every finite field, including nonprime fields. It gives 6,078,976 at $q=2$ and 21,502,555,569 at $q=3$. Chervov reported the former and @saphitv reported the latter in project note 642798. The argument below counts every fiber dimension and works in all characteristics. [Original problem](https://mathoverflow.net/questions/468145) · [Project record](https://lefttosolve.com/p/mo-468145)

## Linear pencils and their degeneracy on a line

For fixed $A,B$, the fiber consists of the linear pencils $X=sC+tD$ commuting with $P=sA+tB$ as a polynomial identity. If its solution space has dimension $d$, it contributes $q^d$. The commuting pairs $[A,B]=0$ are counted in [CommutingPencils.md](CommutingPencils.md). Throughout the next three sections assume $[A,B]\ne0$.

In $W=M_3(K)/KI$, the classes of $A,B$ are independent. They span a projective line in $\mathbf P(W)=\mathbf P^7$. Each such line has $M=q^2(q^2-1)(q^2-q)$ ordered lifted bases $(A,B)$. Both commutativity and fiber dimension are constant under changes of pencil variables and addition of scalar matrices to its two coefficients.

Extend $\bar A,\bar B$ to a basis of $W$. In this basis write
$$
\overline{P^2}= f\bar A+g\bar B+\sum h_j E_j,\qquad
U=(sg-tf,h_1,\ldots,h_6).
$$
The coefficients $f,g,h_j$ are quadratic forms. At each geometric point $[s:t]$, $U$ vanishes precisely when $I,P,P^2$ are dependent. Since $P$ is never scalar, this says that $P$ is noncyclic, or equivalently a scalar plus a rank-one matrix. Indeed, the invariant factors of a nonscalar noncyclic matrix in dimension three have degrees 1 and 2, with the first dividing the second. The rank-one representative of a given nonscalar class is unique, since the difference of two rank-one matrices cannot have rank three.

Suppose first that $U$ is not identically zero. Its homogeneous gcd $G$ has degree $\delta\le2$. In fact, if every $h_j$ vanished, generic cyclicity would make $I,P,P^2$ span the same space as $I,A,B$ over $K(t/s)$. This space is the commutative centralizer of a cyclic matrix, contrary to $[A,B]\ne0$.

**The fiber has dimension $3+\delta$.** Write the class of $X$ as $u\bar A+v\bar B+\sum w_j E_j$, with linear coefficients, and map it to $(sv-tu,w_1,\ldots,w_6)$. This surjects onto tuples consisting of a quadratic and six linear forms, since every binary quadratic is $sv-tu$ for linear $u,v$. On pencils with scalar coordinates restored, the kernel consists of the two scalar directions and one constant multiple of $P$. Over the rational function field the centralizer of $P$ is spanned by $I,P,P^2$. Thus a pencil commutes exactly when its tuple is a rational multiple of $U$. The tuple $U/G$ has no common polynomial factor, so by unique factorization that multiple of $U/G$ must be a polynomial. Homogeneity makes it a binary form of degree $\delta-1$. These multiples have dimension $\delta$, including the zero-dimensional case $\delta=0$. This proves the formula.

The geometric points of the zero divisor of $G$ are the rank-one classes on the line. Its length is at most two over the algebraic closure. A double zero is exactly a tangent line to the rank-one locus at the given point. Here is a direct multiplicity check, valid even in characteristic two. The coordinates of $I\wedge P\wedge P^2$ generate the same local ideal as $U$, since locally one of $s,t$ is a unit. At a rank-one representative $R$ with trace $\tau$, the derivative in direction $H$ vanishes precisely when
$$ RH+HR-\tau H\ \in\ \langle I,R\rangle. $$
This follows by differentiating the wedge and using $R^2=\tau R$; subtracting a scalar from a representative preserves the wedge. For $R=\operatorname{diag}(\tau,0,0)$ with $\tau\ne0$, the condition is that the lower right $2\times2$ block of $H$ is scalar. For $R=E_{12}$ it is $H_{21}=H_{23}=H_{31}=0$. In both cases this is the four-dimensional space of projective tangent directions before projectivization. If $R=u\varphi$, its representatives are $u\psi+z\varphi$ modulo $I,R$. The classes of $z$ modulo $u$ and $\psi$ modulo $\varphi$ give the four free parameters. This proves the double-zero test without any separability assumption on this parameterization.

## Lines consisting entirely of rank-one classes

If $U=0$ identically, the invariant factors over $K(t)$ give a unique eigenvalue $\lambda(t)\in K(t)$ such that $A+tB-\lambda(t)I$ has rank one. It is integral over $K[t]$, being a root of the monic characteristic polynomial, hence is a polynomial. At infinity, $v\lambda(1/v)$ is integral over $K[v]$ because it is an eigenvalue of $vA+B$. Thus $\lambda$ has degree at most one. After scalar shifts, the pencil is generated by two independent rank-one matrices and all its $2\times2$ minors vanish identically. These generators must share an image line or a kernel plane: if both their column factors and their row factors were independent, their sum would have rank two.

Put $L=q^2+q+1$. There are $L$ possible common images, and $L$ possible two-dimensional covector spaces for any given image $Ku$. Exactly one, the annihilator of $u$, gives a commuting pencil. Transposition gives as many lines with a common kernel and no line is counted twice. Hence there are $E=2L(L-1)$ noncommuting lines of this kind. By a simultaneous conjugation and change of pencil variables, the common-image noncommuting type has generators $E_{11},E_{12}$: choose covectors with values 1 and 0 on $u$, then complete a basis. Commuting with $E_{11}$ makes $C$ block diagonal of sizes 1 and 2; commuting with $E_{12}$ leaves five free entries in $D$. The mixed equation determines $D_{12}=C_{11}-C_{22}$ and $D_{13}=-C_{23}$ and imposes no other conditions. This leaves eight parameters. The transposed type has the same dimension.

## Counting noncommuting secants and tangents

Over any field extension the rank-one classes are the pairs $(Ku,\ker\varphi)$ of a line and a plane in the corresponding three-dimensional space, with equality of projective matrix classes precisely equality of these pairs. Over $K$ there are $H=L^2$ such points. Of these $J=L(q+1)$ are nilpotent, meaning $u\in\ker\varphi$. Write $L_2=q^4+q^2+1$ and $P_r=1+q+\cdots+q^r$.

A noncontained noncommuting line has total intersection degree $0,1$ or $2$. A degree-two intersection consists of distinct rational points, a rational double point, or two conjugate points over $\mathbf F_{q^2}$. Denote the counts of these three line types by $S,T_a,F$. Direct incidence counting gives
$$
\begin{aligned}
2S &=H\{H-1-(q+1)^2\}+J-Eq(q+1),\\
T_a&=H P_3-JL-E(q+1),\\
2F &=L_2^2-L_2(q^2+1)-(H-J)-E(q^2-q).
\end{aligned}
$$

For the first count, two distinct rank-one points commute precisely when each image lies in the other's kernel. Indeed, a common nonzero product would force identical image and kernel. For fixed first point there are $(q+1)^2$ mutually incident choices, including the first point itself exactly in the nilpotent case. Remove the ordered pairs on contained noncommuting lines and divide by two.

For the second count there are $P_3$ projective tangent directions per point. A tangent pencil commutes exactly when $[u\varphi,u\psi+z\varphi]=0$. If $\varphi(u)\ne0$ this forces the tangent direction to be zero modulo the chosen point. If $\varphi(u)=0$, the one linear condition $\varphi(z)=\psi(u)$ leaves $L$ projective directions. Subtract the $q+1$ incidences on each contained noncommuting line. Every remaining direction is a double zero by the derivative test.

For the third count take a point over $\mathbf F_{q^2}$ and join it to its Frobenius conjugate. Among the $L_2^2$ points, $L_2(q^2+1)$ have conjugate image inside their kernel, a condition equivalent to both incidence conditions by conjugation. Besides these, the rational nonnilpotent points, numbering $H-J$, coincide with their conjugates and must be removed. Each contained noncommuting line contributes $q^2-q$ nonrational points. Every remaining orbit of two points yields one rational line with a nonsplit intersection.

There are $P_6$ rational lines through any projective point of $\mathbf P^7$. The centralizer of a rank-one matrix has dimension five, so the commuting directions through a rank-one class form a projective plane after quotienting by $I,R$. Thus the number of rational point-line incidences on the noncommuting, noncontained lines is $I_1=H(P_6-L)-E(q+1)$. If $n_j$ denotes the number of such lines of degree $j$, then
$$n_1=I_1-2S-T_a,\qquad n_2=S+T_a+F.$$
All other noncommuting, noncontained lines have degree zero.

## Total

Let $T$ be the number of commuting ordered pairs and $C$ their weighted contribution, both given in the [commuting calculation](CommutingPencils.md). There are $q^{18}-T$ noncommuting ordered pairs. Assign these the baseline weight $q^3$, then replace it on the three exceptional types. The full count is
$$ C+(q^{18}-T)q^3
  +M\big(n_1(q^4-q^3)+n_2(q^5-q^3)+E(q^8-q^3)\big). $$
Expansion gives the polynomial at the top. [Count.py](Count.py) reproduces the expansion and all seven fiber strata. Independent exact enumerations over $\mathbf F_2$, $\mathbf F_3$ and $\mathbf F_4$ agree with all seven predicted strata. The extension-field computation gives 7,479,445,159,936 compatible quadruples. [Four-element field replay](verify_all_gf4.cpp) The proof for general $q$ is the pencil and incidence argument above. Parts of the pencil calculation have been formalized in Lean; the all-field secant and tangent counts are given here on paper. Polynomiality for arbitrary matrix size remains open. [Exact polynomial identity check](CheckPolynomial.py) · [Lean proof for a cyclic pencil member](Pencil.lean)

The canonical noncommuting rank-one line has an explicit Lean-verified bijection between its fiber and eight freely chosen field elements. [Lean proof](Ruling.lean)

The same fiber calculation gives the count for a second polynomial pencil of any prescribed homogeneous degree, including degree zero. [Higher-degree theorem and checks](HigherDegree.md)

Finite extension of the coefficient field preserves every fiber dimension. Lean verifies this for arbitrary matrix size, including the case where a cyclic member of the pencil is available only after scalar extension. [Descent proof](Descent.lean) · [Cyclic-member theorem](CyclicManin.md)
