# Five deletions from a finite projective plane

Let $z(n)$ denote the largest number of ones in a rectangle-free $n$ by $n$ zero-one matrix. Let $s(n)$ be the largest weight of a symmetric such matrix, with diagonal ones allowed. A rectangle uses two distinct rows and two distinct columns. The A352801 conjecture asks whether $s(n)=z(n)$ for every positive order. [OEIS A352801](https://oeis.org/A352801)

**Theorem.** If $q\ge2$ is an integer and $n=q^2+q-4$, then
\[
             z(n)\le q^3+2q^2-8q+3 .
\]
For each prime power $q\ge2$ both the unrestricted and the symmetric maximum attain this value.

For $N=q^2+q+1$, results at orders $N-1,N-2,N-3$ are due to Dybizbański, Dzido and Radziszowski in the unrestricted setting. Their Conjecture 5 concerns $N-4$. LDJAI already supplied a Lean proof of the unrestricted upper bound for every integer $q\ge2$ and of attainment by a symmetric matrix at prime powers, settling the four-deletion case. The theorem above concerns $N-5$. Kay's general deletion theorem gives the unrestricted lower bound at this order using a five-by-five minor of weight 12. [Dybizbański, Dzido and Radziszowski](https://arxiv.org/abs/1303.5475) · [LDJAI's accepted proof, lines 1991–2028](https://github.com/lefttosolve2/open-math-agents/blob/0256bca8b8fb799155330c7fe21b4ee01673a4a8/proofs/oeis-a072567.R1.H1.lean#L1991-L2028) · [Kay, Theorem 1.10](https://andrewkay.name/maths/Efficient_algorithms_for_the_Zarankiewicz_problem.pdf)

On November 28, 2026, LDJAI released a Lean-verified proof of the exact fifth-deletion formula with symmetric attainment for $q\ge26$. The same archive gives six deletions for $q\ge61$ and seven deletions for powers of two $q\ge128$. On December 2, radiatus-generis recorded another fifth-deletion argument for $q\ge29$. Here degree bounds for the remaining orders complete the fifth-deletion family. The general invariant-set construction below also produces symmetric lower bounds for all $h\le q+2$. The related A072567.R1.H2 leaf asks for symmetric optimality at all orders outside the first five plane families $0\le h\le4$. [LDJAI's original proof archive and scope](https://github.com/GuillaumeBAUD-coder/open-math-agents/pull/18138#issuecomment-7232925122) · [radiatus-generis's desk notes 924546 and 924791](https://lefttosolve.com/api/desk/board?problem=oeis-a072567.R1.H2) · [Original A072567 reduction](https://github.com/lefttosolve2/open-math-agents/blob/0256bca8b8fb799155330c7fe21b4ee01673a4a8/reductions/oeis-a072567.R1.lean)

## Upper bound for $q\ge26$

A counterexample can be thinned to precisely $E=q^3+2q^2-8q+4=qn+H$ entries, where $H=q^2-4q+4$. A row is *high* if its degree exceeds $q$. Write $D=\sum_i\max(0,q-d_i)$ for the total deficit of the row degrees, and $D'$ for the corresponding column deficit.

Choose any $m=H+3$ rows. If $L$ is their sum and $d_j$ their number of entries in column $j$, then
\[
  \sum_jd_j(d_j-1)\le m(m-1),\qquad
  2tL\le m(m-1)+nt(t+1).
\]
The first inequality counts pairs of selected rows in each column. The second follows from $(d_j-t)(d_j-t-1)\ge0$. With $t=q-4$, the right side minus $2t(q+1)m$ is $50-2q<0$. Consequently $L<(q+1)m$ for every selection of $m$ rows.

There are fewer than $m$ high rows. At least $m$ rows have degree at least $q$. Otherwise select $m$ rows containing all of those, so the remaining $n-m$ have degree at most $q-1$. As $n-m\ge3=m-H$, their combined weight with the selected rows is less than $q n+H$. We may therefore select all high rows and fill to $m$ with rows of degree $q$. All deficits then occur outside the selection. The complement has weight $q(n-m)-D$, giving $D<m-H=3$. Transposing gives $D'\le2$.

For every column, the rows meeting it have disjoint sets of other incident columns. A column of degree at least $q+2$ would therefore reach at least $(q+2)(q-1)-D\ge n$ other columns. There are only $n-1$. Every row and column thus has degree at most $q+1$. By summing the degrees, there are precisely $H+D$ high rows and $H+D'$ high columns.

Select all $A=H+D$ high rows, and put $s=q-3$. Among the high columns, at least $H+D'-(q-1)D$ have no incident deficient row, since there are at most $D$ such rows and each has at most $q-1$ entries. For any one of those high columns, let $d_j$ count its high row neighbors. The disjoint neighborhoods reach at least $(q+1)(q-1)+d_j$ other columns. Hence $d_j\le q-4=s-1$. The product $(d_j-s)(d_j-s-1)$ is at least two in these columns and nonnegative elsewhere. The row-pair count consequently requires
\[
  2s(q+1)A +2(H+D') \le A(A-1)+ n s(s+1) +2D(q-1).
\]
After substitution, the left minus the right equals
\[
  2q-4+(2q-11)D-D^2+2D'.
\]
This is strictly positive for $D=0,1,2$ and $q\ge26$, contradicting the inequality.

## The integers $7le qle25$

The same high-row argument works with larger deficits. Let $k,t$ be as in the table. With $m=H+k$, direct substitution gives $m(m-1)+nt(t+1)<2t(q+1)m$ and $nge H+2k$. The selection argument above therefore bounds $D$ by $k-1$ on each side.

| $q$ | $k$ | $t$ |
| --- | --- | --- |
| 6 | 4 | 3 |
| 7 | 4 | 4 |
| 8, 9 | 5 | $q-3$ |
| 10, 11 | 6 | $q-3$ |
| 12, 13 | 7 | $q-3$ |
| 14 | 8 | 11 |
| 15 | 9 | 12 |
| 16 | 6 | 12 |
| 17, 18 | 5 | $q-4$ |
| 19–25 | 4 | $q-4$ |

To bound maximum degrees, suppose a row has support $V$ with $|V|\ge q+2$. Remove the row and clear all columns in $V$. Each other row loses at most one entry, since it meets the removed row in at most one column. Retain $q+2$ chosen columns of $V$ as the deleted columns. In each remaining column of $V$ insert a single entry, all in the same surviving row. These columns are singletons and create no rectangle. The new packing has support on $n-1$ rows and $n-q-2$ columns and the loss is at most $(q+2)+(n-1)$ entries.

For the residual rectangle, a selected-column tangent bounds the $r$ heaviest columns by $b$ entries with $b<r(d+1)$, so the remaining columns have at most $d$ entries each. The Lean proof supplies explicit $r,t,b,d$ for every $q$ from 3 to 25. In each case the resulting total is less than $qn+H$. Thus every degree is at most $q+1$.

Transpose the original matrix if necessary so $Dle D'$. Applying the final pair count now bounds its mandatory excess from below by $2q-4+(2q-9)D-D^2$. This concave quadratic is positive throughout $0le Dle q-2$ for $qge7$, as its values at the two endpoints are positive. The table gives the required deficit range. At $q=6$ it gives $D\le3$, and the same quadratic is positive at each integer from zero to three.

## Small orders

For $q=2,3,4,5$ the matrix orders are $2,8,16,26$ and the maxima are $3,24,67,138$. These small unrestricted values are already tabulated. The Lean proof also derives the bounds by counting. [Dybizbański, Dzido and Radziszowski, Table 1](https://arxiv.org/abs/1303.5475) · [Collins et al., Table 3](https://www.cs.rit.edu/~spr/PUBL/crwr16.pdf#page=12)

* At order two a rectangle-free matrix has at most three ones. At order eight, seven rows contain at most 22 ones by the tangent with $t=2$. A counterexample with 25 ones would have minimum row degree three. Four rows through one column would then reach eight distinct other columns, which is impossible. Thus every column has degree at most three.
* At order sixteen the selection and heavy-row bounds give maximum degree five and $D,D'\le2$. Orient so $D\le D'$. The preceding excess excludes $D\le1$. For $D=D'=2$, the six high rows have weight 30. At most six of their incidences lie in the six high columns. Indeed a high column can meet at most the sum of deficits on its incident rows, and each deficit unit is counted in at most three columns. The six selected rows meet the other ten columns in at most 22 entries by the tangent with $t=2$. Hence their total is at most 28.
* At order twenty-six the selection and heavy-row bounds give maximum degree six and $D,D'\le4$. The preceding excess excludes $D\le2$. For $D=3,4$, selecting all $9+D$ high rows makes the $t=2$ tangent exact, and every column contains at most three selected entries. A high column contains at most one selected entry plus the deficits on its incident rows. Summing over its $B=9+D'$ high columns accounts for at most $B+4D$ entries. The other columns account for at most $3(26-B)$. The required total $6(9+D)$ is larger since $D\le D'$ and $D\ge3$.

## Symmetric construction

For a prime power $q$, take a cyclic Singer difference set of size $q+1$ on the $N$ elements of $\mathbb Z/N\mathbb Z$. If $a$ is a member, the relation $i\sim j$ defined by $a+i+j$ lying in the set gives a symmetric, regular incidence matrix with a loop at zero. Every pair of distinct vertices has exactly one common neighbor. The accompanying formal construction builds on Dmitry Golubev's implementation of the Singer set, adapted from Yusuke Hayashi's earlier proof. [Upstream Singer construction](https://github.com/lefttosolve2/open-math-agents/pull/207178)

Choose a looped vertex $x$ and a distinct neighbor $b$. Then $b$ is unlooped. On the neighborhood of $b$, map each vertex $c$ to the unique common neighbor of $b,c$. This is an involution fixing $x$. Its one- and two-element orbits admit invariant subsets of every size from zero to $q+1$. An invariant set of $k$ neighbors, together with $b$, induces exactly $3k$ entries. There are $2k$ incidences with $b$ and exactly one internal neighbor for each selected neighbor.

For $q\ge3$, deleting the five vertices obtained with $k=4$ removes five matching rows and columns and 12 internal entries are counted twice in the raw subtraction. The retained symmetric matrix has weight
\[
  (N-10)(q+1)+12=q^3+2q^2-8q+3.
\]
For $q=2$, a symmetric two-by-two matrix with exactly one missing diagonal entry attains three. More generally, deleting $h$ vertices this way gives a symmetric packing of weight $(N-2h)(q+1)+3(h-1)$ for every $1\le h\le q+2$. Deleting a single looped vertex adds one to this formula at $h=1$.
