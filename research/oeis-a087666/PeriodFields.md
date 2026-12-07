# Number fields from periodic words in floor approximate squaring

**Kishan Bagaria, with Codex. December 7, 2026.**

The numerator map for OEIS A087666 is $T(x)=x(x-r)/3$, where $r\in\{0,1,2\}$ is the residue of $x$ modulo 3. This formula extends to the 3-adic integers. Fix a word $w=(r_0,\ldots,r_{m-1})$ of length $m\ge1$ in the digits 1 and 2. The repeating word specifies one 3-adic point of $T$. We determine its exact algebraic degree for a class of words, including every arrangement of 32 ones and 489 twos. All those points have degree **$2^{521}-1$**. Our earlier work gave a linear degree bound for words with one exceptional digit. The results here concern the algebraic periodic points. Whether all ordinary integer starting values $n\ge6$ reach an integer in the OEIS recurrence remains open. [OEIS A087666](https://oeis.org/A087666) · [Previous periodic-word result](https://github.com/KishanBagaria/open-math-agents/blob/4c0e216bfb47fa60f3a75003b1922fdf2b7492ba/research/oeis-a087666/ApproximateSquaring.md)

## Return polynomials

Use the polynomial branch $F_r(X)=X(X-r)/3$. Starting with $A_0=X,D_0=1$, set

$$A_{j+1}=A_j(A_j-r_jD_j),\qquad D_{j+1}=3D_j^2.$$

Then $A_j/D_j$ is the first $j$ branches composed in the prescribed order. Write $P_w=A_m-D_m X$ and $Q_w=P_w/X$. Both polynomials are monic in $\mathbb Z[X]$, with degrees $2^m$ and $2^m-1$. The periodic point of $T$ for the repeating word is a nonzero root of $Q_w$.

**Theorem.** Say $w$ has $a$ ones and $b$ twos, with $a,b>0$. If $L(Y)=Y^b(Y+1)^a+1$ is primitive over $\mathbb F_2$, then $Q_w$ is irreducible over $\mathbb Q$. For a root $\alpha$ let $K=\mathbb Q(\alpha)$. The prime 2 is inert in $K$, the prime 3 splits completely, and the index of the exhibited order satisfies

$$v_3\big([\mathcal O_K:\mathbb Z[\alpha]]\big)=(2^{m-1}-1)(2^m-m-1).$$

### Why 2 is inert

Modulo 2, every $D_j$ is 1. On the algebraic closure of $\mathbb F_2$ let $S(x)=x^2$. The two branch maps reduce respectively to $S+I$ and $S$. These commute. Thus $P_w$ becomes the linearized polynomial $L(S)(x)$, independently of the order of the digits.

Here is the classical primitive-polynomial criterion in this setting. The derivative of $L(S)(X)$ is 1 since $L(0)=1$. Its roots form an $m$-dimensional vector space $V$ over $\mathbb F_2$. On $V$, $L(S)=0$. As $L$ is irreducible, $V$ is a vector space over $\mathbb F_2[Y]/(L)$ with the class of $Y$ acting by $S$. Comparing sizes shows this vector space has dimension one. Primitivity means this class generates the multiplicative group of the field. Frobenius therefore traverses all $2^m-1$ nonzero roots in a single orbit. The reduction of $Q_w$ is irreducible and separable of full degree. Gauss's lemma gives rational irreducibility, and the discriminant/index criterion gives inertness at 2. The linearized-polynomial criterion is classical; the application here is the specific return polynomial and its dependence only on digit counts. [Khachatrian and Kyureghyan, Theorem 2.3](https://noad.sci.am/Content/136120/25.pdf)

### Why 3 splits, including the exact discriminant valuation

These conclusions about $P_w$ and $Q_w$ over $\mathbb Q_3$ hold for **every** word, without the primitivity assumption. For a prescribed branch $F_r$ there are two inverse choices on $\mathbb Z_3$, one in each residue $0,r$. On the input disk $x=c+3v$ with $c=0$ or $r$, the image is $3v^2+(2c-r)v$ since $c(c-r)=0$. Differences of two such images equal $(v-v')(3(v+v')+2c-r)$, with the second factor a 3-adic unit. Therefore the induced map on the parameter $v$ is bijective modulo each $3^k$, and hence on $\mathbb Z_3$. Each inverse choice is a contraction with exact distance ratio $1/3$.

Choose one inverse disk at each position of $w$ and compose the $m$ inverse maps in reverse time order to recover the initial point. The contraction has a unique fixed point in $\mathbb Z_3$. Two choices with a common initial prefix of length $k<m$ give roots whose difference has valuation exactly $k$: after the first $k$ forward steps the roots have different residues, and the inverse branches multiply distance by $1/3$ at each step. Thus all $2^m$ choices give different roots and exhaust the degree of $P_w$. The choice of disk $r_j$ at each position gives the OEIS periodic point. The other inverse-disk choices solve the fixed prescribed polynomial composition and can differ from the OEIS digit rule. The all-zero disk choice gives the root zero.

With $N=2^m$, the number of ordered pairs of distinct choices sharing at least $k$ initial disks is $N(2^{m-k}-1)$, for $1\le k<m$. Summing yields

$$v_3(\operatorname{disc}P_w)=N(N-m-1).$$

For the zero label alone, the sum of the valuations of its differences from the other roots is $\sum_{k=1}^{m-1}(2^{m-k}-1)=N-m-1$. Removing both orders of those pairs gives

$$v_3(\operatorname{disc}Q_w)=(N-2)(N-m-1).$$

If $Q_w$ is irreducible, then $K\otimes\mathbb Q_3$ is a product of $N-1$ copies of $\mathbb Q_3$. The field discriminant is a 3-adic unit, and $\operatorname{disc}Q_w=[\mathcal O_K:\mathbb Z[\alpha]]^2\operatorname{disc}K$ gives the index formula.

## An explicit degree

For $m=521$, $a=32$ and $b=489$ the polynomial $L$ is the reciprocal of $Y^{521}+Y^{32}+1$. Its reciprocal is primitive exactly when it is. Rabin's irreducibility test here needs only $Y^{2^{521}}\equiv Y$ modulo the trinomial and $\gcd(Y^2-Y,Y^{521}+Y^{32}+1)=1$, since 521 is prime. The latter follows by evaluation at 0 and 1. The former identity is verified in the companion calculation. The Lucas–Lehmer residue for $2^{521}-1$ is zero, so this integer is prime. Every root of the irreducible trinomial differs from 0 and 1, and consequently has multiplicative order $2^{521}-1$. The ternary period is exactly 521 for every such word because 521 is prime and both digits occur. Smaller verified choices include $(m,a,b)=(3,1,2),(7,1,6),(127,1,126)$. Binary trinomial tests and Mersenne-exponent primitivity have a long literature. [Brent, Larvala and Zimmermann, *A fast algorithm for testing reducibility of trinomials mod 2*](https://maths-people.anu.edu.au/~brent/pd/rpb199.pdf)

`WordAction.lean` proves the characteristic-two composition identity. `TreeDiscriminant.lean` proves the exact ordered prefix-valuation sum by induction for all word lengths. `Primitive.py` checks the two modular arithmetic certificates. `TrinomialCertificates.lean` independently checks the 521 binary Frobenius computation and the Lucas–Lehmer residue in the Lean kernel. The 3-adic lifting, field-theoretic conclusions and application of the finite-field criterion are proved in this manuscript.
