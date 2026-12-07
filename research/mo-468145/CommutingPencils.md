# Counting commuting Manin pencils of size three

Let $k=\mathbf F_q$ be any finite field. We count ordered quadruples of $3\times3$ matrices satisfying

$$
[A,B]=[A,C]=[B,D]=0,\qquad [A,D]+[B,C]=0,
$$

where $[X,Y]=XY-YX$. The last three equations are the coefficients of the polynomial identity $[sA+tB,sC+tD]=0$. The first equation selects the commuting contribution to Alexander Chervov’s Manin matrix point-count question. The unrestricted count also includes pairs with $[A,B]\ne0$. [Original question](https://mathoverflow.net/questions/468145)

**Theorem.** Write $L=q^2+q+1$ and let

$$
T=q^{12}+q(q-1)L^2(q^5-q^3)+q(q^9-q^3).
$$

The commuting contribution equals

$$
\begin{aligned}
q^6T&+q^2(q^{18}-q^6)+q^2(q^2-1)L^2(q^{10}-q^6)\\
&+2q^2L(q^2-1)(q^2-q)(q^8-q^6).
\end{aligned}
$$

For a fixed commuting pair $(A,B)$, call the solution space of $(C,D)$ its fiber. The distribution of fiber dimensions is as follows.

| Dimension | Number of ordered commuting pairs |
|---:|---:|
| 18 | $N_{18}=q^2$ |
| 10 | $N_{10}=q^2(q^2-1)L^2$ |
| 8 | $N_8=2q^2L(q^2-1)(q^2-q)$ |
| 6 | $T-N_{18}-N_{10}-N_8$ |

## Cyclic matrices and rank-one shifts

A matrix $X$ is cyclic if some $v,Xv,X^2v$ are a basis. Its centralizer is $k[X]$ of dimension three. Indeed, an endomorphism commuting with $X$ is determined by its value on $v$, and every possible value is obtained from a polynomial in $X$ of degree at most two.

Every nonscalar noncyclic $3\times3$ matrix has the unique form $aI+R$ with $a\in k$ and $R$ of rank one. By rational canonical form its nonconstant invariant factors have degrees $1,2$ (three factors of degree one would make the matrix scalar). The smaller factor $z-a$ divides the larger. Hence the eigenspace for $a$ has dimension two over $k$. Conversely, a two-dimensional eigenspace prevents cyclicity. Uniqueness follows since a difference of two rank-one matrices has rank at most two, whereas a nonzero scalar matrix has rank three. In particular no eigenvalue extraction over an extension is needed.

The centralizer of a rank-one $R$ has dimension five. Write $R=u\varphi$ for a column $u$ and a covector $\varphi$. If $\varphi(u)\ne0$, the distinct eigenspaces have dimensions one and two, so the centralizer has dimension $1+4$. If $\varphi(u)=0$, put $R=E_{12}$ in a suitable basis. Its centralizer has the form

$$
\begin{pmatrix}a&b&c\\0&a&0\\0&h&i\end{pmatrix}.
$$

There are $L$ lines and $L$ planes in $k^3$. Prescribing the image line and kernel plane leaves $q-1$ choices for their rank-one map, through the one-dimensional quotient by the kernel. Thus there are $q(q-1)L^2$ nonscalar noncyclic matrices, $q$ scalar matrices, and the rest are cyclic. Summing the cardinalities of their centralizers gives $T$, the total number of commuting ordered pairs.

## Fiber dimensions

An invertible change of the two pencil variables simultaneously changes the coefficients of both pencils and gives a linear isomorphism on fibers. Independent scalar shifts in $A,B$ have no effect on any commutator. These facts hold in characteristic two, since the pencil identity is a formal polynomial identity.

If some linear combination of $A,B$ is cyclic over a field extension $K/k$, make it the first coefficient $A'$ over $K$. Its centralizer $K[A']$ contains $B'$ because the first pair commutes. The first fiber equation gives $C'\in K[A']$, so $[B',C']=0$. The cross equation now gives $D'\in K[A']$. Conversely all $(C',D')\in K[A']^2$ work. The dimension is six and descends to $k$ because the rank of a matrix of linear equations over $k$ is unchanged by extension. This handles pencils having a cyclic combination only over a larger field.

It remains to classify pairs for which neither coefficient is cyclic. A scalar pair has fiber dimension eighteen. If only one coefficient is nonscalar, or both rank-one shifts are proportional, a change of pencil variables and scalar shifts gives $(R,0)$ with $R$ rank one. Both unknowns lie in its centralizer, so the dimension is ten.

Suppose the rank-one shifts $R=u\varphi$ and $S=v\psi$ are linearly independent. Their commutativity implies $RS=SR=0$. Indeed, equality of nonzero products would force both their image lines and their covector lines to agree, making $R,S$ proportional. If $\operatorname{tr}R=\varphi(u)\ne0$, split off $\operatorname{im}R$ from $\ker R$. The map $S$ kills the first summand and restricts to a rank-one map on the second, where it is cyclic in dimension two. Over $k(t)$ the matrix $R+tS$ has on the first summand the eigenvalue $\operatorname{tr}R$ and on the second the characteristic polynomial $z(z-t\operatorname{tr}S)$. These have no common root, so the minimal polynomial of $R+tS$ has degree three. This is the cyclic case. Exchanging $R,S$ treats a nonzero trace of $S$.

We are left with $R^2=S^2=RS=SR=0$. Thus $\operatorname{im}R+\operatorname{im}S\subseteq\ker R\cap\ker S$. If their images differ, their span has dimension two and their kernel planes coincide. If their images agree, their covectors are independent and the kernels differ. Consequently these two possibilities are disjoint. In the common-image case choose its basis vector $u$ and choose two further basis vectors dual to the induced independent covectors on $k^3/ku$. This gives exactly $(R,S)=(E_{12},E_{13})$. The common-kernel case is its transpose up to simultaneous conjugacy. Every basis and normal form in these two cases is defined over $k$.

For $(E_{12},E_{13})$ the three equations give exactly

$$
 C=\begin{pmatrix}a&b&c\\0&a&0\\0&h&i\end{pmatrix},\qquad
 D=\begin{pmatrix}d&e&f\\0&d-h&a-i\\0&0&d\end{pmatrix}.
$$

The eight displayed parameters can be recovered from entries and may be chosen freely. Transposing sends fibers to fibers, since a transposed commutator changes sign. Both types therefore have dimension eight.

## Counting the exceptional pairs

Both scalar entries can be specified independently in $q^2$ ways. This gives $N_{18}$. For dimension ten choose a rank-one direction modulo scalars. There are exactly $L^2$ directions, one for each image and kernel. Indeed, if $S=cR+bI$ with $c\ne0$ and both $R,S$ rank one, the rank bound forces $b=0$. For a representative of each direction choose any nonzero coefficient pair in $k^2$ and add independent scalar shifts to the resulting two matrices. This gives $N_{10}$ without repetition.

For the dimension-eight common-image type, first choose the common line $U$. Then $R,S$ are an ordered basis of the two-dimensional space $\operatorname{Hom}(k^3/U,U)$. Conversely every ordered basis gives two independent square-zero maps with that common image. There are $(q^2-1)(q^2-q)$ bases. The two scalar shifts are unique, and transposition supplies an equal, disjoint common-kernel count. This gives $N_8$. Every remaining commuting pair has dimension six by the classification. Summing $q^d$ for the four strata proves the formula.

## Checks and prior work

Two independent enumerations of the linear system give the following counts. They agree with all four predicted strata. The proof above applies to nonprime fields as well.

| $q$ | Dimension 6 | Dimension 8 | Dimension 10 | Dimension 18 | Commuting quadruples |
|---:|---:|---:|---:|---:|---:|
| 2 | 6,528 | 336 | 588 | 4 | 2,154,496 |
| 3 | 786,024 | 11,232 | 12,168 | 9 | 4,851,997,281 |

Sharma classifies commuting tuples by their joint centralizer and counts simultaneous similarity classes in small dimensions. The Manin fiber uses a different invariant. For example, $(E_{12},E_{13})$ has three-dimensional common centralizer (impose both commutation conditions in the displayed form for $C$), and its pencil fiber has dimension eight. A commuting pair containing a cyclic matrix also has three-dimensional common centralizer, with pencil fiber dimension six. [Sharma, Section 4](https://arxiv.org/abs/1409.2698)

In the Left to Solve record, @wtho704 gave the unrestricted size-two count in note 88795. @saphitv gave the fixed-pair kernel formula and the unrestricted size-three checks at $q=2,3$ in note 642798. The reduction `mo-468145.R1` separates commuting and noncommuting first coefficients. The theorem above evaluates its commuting contribution for size three over every finite field. The companion Lean theorem `OMA.ManinRankThree.exceptional_card` checks the eight-parameter fiber. The complete classification and its counting argument are given here on paper. [Project desk](https://lefttosolve.com/p/mo-468145)
