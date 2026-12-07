# Six and seven deletions from a projective-plane order

Let $Z(n)$ be the largest number of ones in a square binary matrix with no all-one rectangle, and let $Z_{\rm sym}(n)$ be the maximum when the matrix must also be symmetric. Put $N=q^2+q+1$.

## Six deletions

For every prime power $q$, both maxima at $n=N-6$ equal

$$
Z(n)=Z_{\rm sym}(n)=q^3+2q^2-10q+5+\mathbf 1_{q=3}.
$$

At $q=3$ the order is 7 and the Fano plane supplies the extra incidence. The upper estimate holds for every integer $q\ge2$.

LDJAI’s earlier Lean proof gave the equality for prime powers $q\ge61$ and the symmetric lower construction over every finite field. Published tables cover $q\le5$. The present proof fills the intervening 21 prime-power parameters from 7 through 59. [LDJAI’s proof archive](https://github.com/lefttosolve2/open-math-agents/pull/18138#issuecomment-7232925122) · [Collins et al., Table 3](https://www.cs.rit.edu/~spr/PUBL/crwr16.pdf#page=12)

| $q$ | Matrix order | Maximum ones |
|---:|---:|---:|
| 7 | 51 | 376 |
| 8 | 67 | 565 |
| 9 | 85 | 806 |

## Seven deletions

Put (U$q$=q^3+2q^2-12q+8). Every prime power satisfies

$$
U$q$-1\ \le\ Z_{\rm sym}$N-7$\ \le\ Z$N-7$\ \le\ U$q$.
$$

Every power of two $q\ge2$ attains (U$q$) symmetrically. The upper estimate also holds for every integer $q\ge2$. For a given odd prime power, the remaining question is which of the two integers is attained by each maximum. Published small examples include $q=5$, for which $Z(24)=122=U(5)-1$. The supplied Lean development bounds it between 122 and 123. [Collins et al., Table 3](https://www.cs.rit.edu/~spr/PUBL/crwr16.pdf#page=12)

| $q$ | Matrix order $N-7$ | Exact maximum ones |
|---:|---:|---:|
| 8 | 66 | 552 |
| 16 | 266 | 4,424 |
| 32 | 1,050 | 34,440 |
| 64 | 4,154 | 269,576 |

LDJAI had proved the unrestricted upper estimate for $q\ge127$ and equality for powers of two $q\ge128$. Kay’s deletion principle supplies the underlying unrestricted construction using a Fano subplane in characteristic two. [Prior Lean results](https://github.com/lefttosolve2/open-math-agents/pull/18138#issuecomment-7232925122) · [Kay, Theorem 1.10](https://andrewkay.name/maths/Efficient_algorithms_for_the_Zarankiewicz_problem.pdf#page=4)

## Why the bounds meet

In a projective plane of order $q$, every row and column has $q+1$ ones. Removing the same $h$ indices from both axes of a symmetric incidence matrix leaves (N$q+1$-2h$q+1$+w) ones, where $w$ is the number of incidences among the deleted indices. For six indices we use $w=16$. For seven, take the seven nonzero binary triples and transform $(x,y,z)$ to $(x,z,y-z)$. Under the polarity with bilinear form $xx'-yy'+zz'$, twenty pairings vanish over the integers. Exactly one more pairing vanishes in characteristic two. This gives a single symmetric construction for both cases. The formal coordinate argument builds on LDJAI’s projective-plane code. [Merged coordinate proof](https://github.com/lefttosolve2/open-math-agents/pull/40107)

For the upper bounds, assume a board has one more incidence than the proposed maximum and keep precisely that many ones. Removing a high-degree row and several incident columns leaves a smaller rectangle. Each other row meets the removed columns at most once. Counting ordered pairs in the remaining rectangle bounds the original degree. Next count pairs of high rows that meet in a column. Any two rows meet at most once. The inequality $d(d-1)\ge2td-t(t+1)$ permits different integer choices of $t$ on high columns and on the other columns. A second incidence count bounds the edges between the high rows and high columns in terms of the total degree deficit. The two estimates rule out the proposed extra incidence. At seven deletions and $6\le q\le20$, the argument also tracks the rows and columns of degree $q+2$. Lean checks the resulting finite inequalities in both orientations.

## Formal statements

The combined source exports `sixth_deletion_exact`, `seventh_upper_all`, `seventh_deletion_two`, and `seventh_deletion_interval`. The project reduction uses them to remove all six-deletion cases and all seven-deletion cases at powers of two from the remaining symmetry problem. The general equality $Z_{\rm sym}(n)=Z(n)$ remains open.
