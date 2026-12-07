# The Smith form and inertia of the symmetrized Boolean inclusion matrix

Let $Z_n(S,T)=[S\subseteq T]$ for subsets of an $n$-set, and put $M_n=Z_n+Z_n^t$. The question of Mare asks whether $M_n$ has exactly $n+1$ distinct rational irreducible characteristic factors for $n\ge2$. The following two computations determine its integer cokernel and the signs of its real eigenvalues. Rational irreducibility remains open. [Original question](https://mathoverflow.net/questions/369515)

## Integer normal form

For even $n\ge0$, the Smith diagonal of $M_n$ has $(2^n+2)/3$ twos and all other entries one. For odd $n$, it has one three, $(2^n-2)/3$ zeros, and all other entries one.

In bit coordinates put $U=\left(\begin{smallmatrix}1&1\\0&1\end{smallmatrix}\right)$. Then $Z_n=U^{\otimes n}$, an integral unimodular matrix. Write $T=-U^{-1}U^t$. Multiplying $M_n$ on the left by $Z_n^{-1}$ gives $I+(-1)^nT^{\otimes n}$. In the basis $e=(1,0)^t$, $f=(0,-1)^t$, the action is $e\mapsto f\mapsto-e-f\mapsto e$. Denote this integral cyclic-group module by $V$, and denote by $R$ the rank-three integral module whose basis is cyclically permuted.

There is an integral decomposition $V\otimes V=\mathbf Z\oplus R$. In the ordered basis $ee,ef,fe,ff$ (juxtaposition denotes tensor product), a fixed vector is $v=ee+fe+ff$, and $ee,ff,(e+f)(e+f)$ form a three-cycle. These four vectors are a unimodular basis. In these new coordinates a vector $(a,b,c,d)$ has entries $(c-b,a-c,d-c,b)$. Further, for every integral cyclic-group module $W$ with free underlying abelian group of rank $h$, $W\otimes R\cong R^h$ with the diagonal action. Given a basis $w_i$ of the underlying abelian group and a cyclic basis $e_j$ of $R$, use the $h$ three-cycles $T^jw_i\otimes e_j$. The change of basis on each fixed $j$ is unimodular.

Start with $V^{\otimes0}=\mathbf Z$ carrying the trivial action. Induction using the two decompositions shows that $V^{\otimes n}$ has one distinguished summand, trivial in even degree and $V$ in odd degree. All remaining summands are regular, so their number is $(2^n-1)/3$ or $(2^n-2)/3$ respectively. On a regular summand the cokernel of $I-T$ is $\mathbf Z$ and that of $I+T$ is $\mathbf Z/2$, by identifying each basis generator with the next or its negative. On the trivial line $I+T$ acts by two. On $V$, the difference $I-T$ has determinant three and an entry equal to one, so its Smith diagonal is $(1,3)$. This proves the stated normal form.

### The entire integral pencil

The same integer changes of bases work simultaneously for all $aZ_n+bZ_n^t$. Write $c=(-1)^n b$ and $g=\gcd(|a|,|b|)>0$. Its cokernel is a direct sum of the following groups (an invariant factor zero denotes a free cyclic group).

* Each regular summand contributes cyclic groups of orders $g,g,|a^3+c^3|/g^2$. The block is $aI+cP_3$, with $P_3$ a three-cycle. Its entries have greatest common divisor $g$, its two-rowed minors have greatest common divisor $g^2$ because they include $a^2,ac,c^2$ up to sign, and its determinant is $a^3+c^3$.
* In even dimension the distinguished summand contributes one cyclic group of order $|a+b|$.
* In odd dimension the distinguished block is $\left(\begin{smallmatrix}a&b\\-b&a+b\end{smallmatrix}\right)$ and contributes cyclic groups of orders $g,(a^2+ab+b^2)/g$.

The factors listed for separate summands specify the group directly; obtaining a globally ordered Smith diagonal for general $a,b$ requires combining the elementary divisors prime by prime. If $a=b=0$ the full matrix is zero. The formula for $M_n$ uses $a=b=1$.

## Generalized eigenvectors and ordinary inertia

Set $H=U+U^t$, $A_n=H^{\otimes n}$, and $r=(3+i\sqrt3)/2$. A direct calculation with
$$
P=\begin{pmatrix}1&1\\r-2&1-r\end{pmatrix},\qquad D=\operatorname{diag}(r,3-r)
$$
gives $3UP=HPD$ and $3U^tP=HP\bar D$. The determinant of $P$ is $3-2r$. Tensoring the identities and adding them gives
$$
3^nM_n P^{\otimes n}=A_nP^{\otimes n}\operatorname{diag}(w_s),\qquad
w_s=2\,3^{n/2}\cos((n-2|s|)\pi/6)
$$
for each binary string $s$ of length $n$. Thus each displayed weight appears with binomial multiplicity before equal values are collected. This gives the cubic annihilator $X^3-3^{n+1}X$ in odd degree and the quartic $(X^2-3^n)(X^2-4\cdot3^n)$ in even degree for the operator $3^n A_n^{-1}M_n$.

As $A_n$ is positive definite, the signs of its generalized eigenvalues give the ordinary inertia of $M_n$ by congruence with $A_n^{-1/2}M_n A_n^{-1/2}$. For positive even $n$ the positive, negative and zero indices are
$$
(2^{n-1}+2\cdot3^{n/2-1},\ 2^{n-1}-2\cdot3^{n/2-1},\ 0).
$$
For odd $n$ the indices are
$$
\left((2^n+1)/3+3^{(n-1)/2},\ (2^n+1)/3-3^{(n-1)/2},\ (2^n-2)/3\right).
$$
For $n=0$ the one entry is 2. To verify the formulas, put $\theta=(n-2k)\pi/6$ and sum over $k$ with binomial weights. The sum of $\cos(j\theta)$ is $(2\cos(j\pi/6))^n$. In odd degree the sign equals $2\cos\theta/\sqrt3$, and the number of zeros follows from the integer normal form. In even degree the sign equals $(4\cos\theta-\cos3\theta)/3$.

The formulas also distinguish reversal and symmetric-power sectors used in the factorization problem. For $n>0$, full complementation exchanges the two columns of $P$ up to reciprocal phases: writing $\omega=r-2$, the coordinate swap sends $(1,\omega)$ to $\omega(1,\bar\omega)$. Complementary bit strings therefore give equal weights and split as one line in each complementation sector. Each sector has exactly half the full inertia. On the symmetric-power subspace spanned by the sums of the columns of each weight $k$, the same formula applies with one copy for each $k$, dropping the binomial weights. Each pair $k<n-k$ contributes one copy to each sign sector. If $n$ is even, the central weight $k=n/2$ contributes one positive line to the plus sector. These statements concern the ordinary restrictions because $M_n$ and $A_n$ preserve the subspaces and $A_n$ remains positive definite there.

## An explicit bound on the ordinary spectral radius

Let $\varphi=(1+\sqrt5)/2$, $\beta=(1+\sqrt2)/\varphi^2<1$, and let $\rho_n$ be the ordinary spectral radius of $M_n$. Then
$$
\varphi^n\le\rho_n\le\varphi^n\sqrt{1+3\beta^n}.
$$
Write $C=Z_n$. Entrywise, $M_n^2\ge CC^t$, so Perron monotonicity yields the lower bound. For the upper bound use $B=[C\ C^t]$, so $BB^t=CC^t+C^tC$. The diagonal blocks of $B^tB$ have norm $\|C\|^2$ and the off-diagonal part has norm $\|C^2\|$. Consequently $\|M_n^2\|\le\|C\|^2+3\|C^2\|$. The two singular-value calculations in dimension two give $\|U\|=\varphi$ and $\|U^2\|=1+\sqrt2$. Multiplicativity of the spectral norm under tensor products gives the result.

## Prior work and verification

Ballantine, Frechette and Little determined the Boolean determinant. Previous Left to Solve work includes the odd-rank nullity, the symmetric-power decomposition, complementary blocks, and the lower bound of $n+1$ distinct irreducible factors. The present calculations give an elementary integral module decomposition and generalized eigenframe for this particular Boolean matrix. Tensor-product descriptions and signature formulas also occur classically for Fermat–Pham–Brieskorn Seifert forms; the two-dimensional integral factor differs from the usual upper triangular Seifert conventions by simultaneous coordinate signs. This text makes no historical priority claim about signature theory. [Ballantine, Frechette and Little](https://arxiv.org/abs/math/0403401) · [Matumoto, *On the signature invariants of a non-singular complex sesqui-linear form*](https://webhomes.maths.ed.ac.uk/~v1ranick/papers/matumoto3.pdf) · [Project board](https://lefttosolve.com/p/mo-369515)

The accompanying Lean file `BooleanPencil.lean` checks the tensor factorization of multiplication, the Boolean inclusion entries, the nonsingular-frame identity, and the full generalized diagonalization over any commutative ring admitting $r^2=3r-3$. `SmithBlocks.lean` checks the action on the integral generator and the explicit unimodular decomposition $V\otimes V\cong\mathbf Z\oplus R$. The ordinary inertia formulas, Smith-form induction, sector formulas and spectral-radius estimates are proved in the text.
