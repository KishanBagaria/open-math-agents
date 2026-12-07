# Symmetric extremal rectangle-free matrices near projective-plane orders

Let $z(n)$ denote the largest number of ones in an $n$ by $n$ zero-one matrix with no all-one two-by-two submatrix, and let $s(n)$ be the corresponding maximum for symmetric matrices. Diagonal ones are allowed. The A352801 conjecture asks whether $s(n)=z(n)$ for every $n$. [OEIS A352801](https://oeis.org/A352801)

For every prime power $q\ge2$, put $N=q^2+q+1$ and $B=q^3+2q^2$. The following conclusions hold.

| Matrix order | Certified symmetric maximum and bounds |
| --- | --- |
| $N-1$ | $s(N-1)=z(N-1)=B$ |
| $N-2$ | $s(N-2)=z(N-2)=B-2q$ |
| $N-3$ | $s(N-3)=z(N-3)=B-4q+1$ |
| $N-4$, $q\ge10$ | $B-6q+2\le s(N-4)\le z(N-4)\le B-6q+3$ |

The three unrestricted exact values are due to Dybizbański, Dzido and Radziszowski. Their Conjecture 5 predicts the lower endpoint of the fourth row. The computation below exhibits symmetric matrices attaining the three optima and the conjectured fourth value. Kay's deletion principle gives the corresponding weight identity for arbitrary choices of deleted rows and columns. [Dybizbański, Dzido and Radziszowski, Theorems 2–4 and Conjecture 5](https://arxiv.org/abs/1303.5475) · [Kay, Theorem 1.10](https://andrewkay.name/maths/Efficient_algorithms_for_the_Zarankiewicz_problem.pdf)

## Simultaneous row and column deletions

Choose a Singer difference set $D$ in the cyclic group of order $N$ and $a\in D$. Define $i\sim j$ when $a+i+j\in D$. This relation is symmetric, every row contains $q+1$ ones, and $0\sim0$. Each nonzero difference occurs once among ordered pairs of distinct elements of $D$. Thus two distinct vertices have a unique common neighbor. This proves rectangle-freeness and gives the incidence property needed below. The formal construction uses Dmitry Golubev's project implementation of the Singer set, adapted from Yusuke Hayashi's proof. [Upstream Singer proof](https://github.com/lefttosolve2/open-math-agents/pull/207178)

Let $a_0$ be a looped vertex and $b\ne a_0$ a neighbor of $a_0$. Then $b$ has no loop, since otherwise the two rows $a_0,b$ would share columns $a_0,b$. For each $c$ in the neighborhood $\Gamma(b)$, let $f(c)$ be the unique common neighbor of $b,c$. The relation is symmetric, so $f$ is an involution on $\Gamma(b)$. It fixes $a_0$. An involution with a fixed point on a finite set has invariant subsets of every cardinality. Indeed, its orbits consist of pairs and singletons, and the presence of a singleton fills the gaps between the even sizes.

For $0\le k\le q+1$, take an invariant set $T\subseteq\Gamma(b)$ of size $k$. The set $U=\{b\}\cup T$ contains exactly $3k$ internal matrix entries. The center contributes $2k$ incidences, and each row $c\in T$ has the unique neighbor $f(c)$ within $T$. Removing the rows and columns indexed by $U$ leaves a symmetric rectangle-free matrix. The retained weight is
\[
  (N-2h)(q+1)+3(h-1),\qquad h=k+1.
\]
For $h=1$, deleting the looped vertex instead improves the displayed bound by one. These constructions apply for every $1\le h\le q+2$. They supply the table's lower bounds.

## Counting upper bounds

Fix $m$ selected rows, write $e$ for their number of ones, and let $d_j$ be the number of selected rows meeting column $j$. Rectangle-freeness gives $\sum_jd_j(d_j-1)\le m(m-1)$. For every nonnegative integer $t$ the inequality $(d_j-t)(d_j-t-1)\ge0$ yields
\[
  2te\le m(m-1)+nt(t+1).
\]
If the right side is below $2t(q+1)m$, the largest $m$ row weights sum to less than $(q+1)m$. Every remaining row then has weight at most $q$, so the full weight is below $qn+m$.

| Deletion count $h$ | $m$ | $t$ | Range |
| --- | --- | --- | --- |
| 1 | $q^2+1$ | $q$ | $q\ge2$ |
| 2 | $q^2-q+1$ | $q-1$ | $q\ge2$ |
| 3 | $q^2-2q+2$ | $q-2$ | $q\ge4$ |
| 4 | $q^2-3q+4$ | $q-3$ | $q\ge10$ |

In the last line the difference $2t(q+1)m-m(m-1)-nt(t+1)$ equals $2q-18$. For three deletions the two small cases use $z(4)\le9$ and $z(10)\le34$. At order ten, the inequality with $m=6,t=2$ bounds the six heaviest rows by 22 entries, and the other four each have at most three.

## Remaining obligations

For four deletions it suffices to handle matrices exceeding $B-6q+2$. At $q\ge10$ their only possible weight is $B-6q+3$. Either excluding this weight or constructing a symmetric matrix of that weight would settle the corresponding order. At other orders, the remaining obligation concerns matrices beating every applicable construction above. The supplied Lean reduction is conditional on these two obligations. Its symmetric constructions, upper bounds, and equality for one through three deletions are unconditional theorems.
