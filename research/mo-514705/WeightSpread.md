# The optimal spread of positive coordinate weights in codimension four

Let $U$ be a finite set, $|U|=m+4$, and let $\mathcal F\subseteq 2^U$ be union-closed and contain $U$. For a set $B\subseteq U$ of size $m$ and $i\notin B$, let $b_i(B)$ count members of $\mathcal F$ containing $B$ and $i$, minus the number containing $B$ but missing $i$. We seek a **single positive weight vector**, independent of $B$, for which
$$\sum_{i\notin B}w_i b_i(B)\ge0\qquad (|B|=m).$$
The spread of the vector is $\max w_i/\min w_i$. This quantitative question refines the codimension-four case of Phan's union-closed conjecture. Earlier submissions give a universal averaging measure or a coordinate satisfying the inequality for arbitrary nonnegative monomial coefficients. Here we require every coordinate to have positive weight and determine the optimal worst-case spread. [Phan's question](https://mathoverflow.net/questions/514705) · [Earlier four-point proof](https://github.com/lefttosolve2/open-math-agents/pull/101928) · [Independent submitted proof](https://github.com/lefttosolve2/open-math-agents/pull/191205)

**Theorem.** Every such family has weights in $\{1,3\}$ satisfying every displayed inequality. The least universal spread is exactly $3$, even for $m=1$.

Let $\mathcal D=\{U\setminus A:A\in\mathcal F\}$. It contains $\varnothing$ and is closed under intersection. If some $D\in\mathcal D$ contains $i$, let $D_i$ be the intersection of all such $D$. This is a member of $\mathcal D$. Call two supported coordinates twins when their $D_i$ are equal. Give $i$ weight three if $D_i$ exists and either $|D_i|\ge4$, or $|D_i|\ge2$ and $i$ has no other twin. Give all other coordinates weight one.

To check the rule at $B$, put $C=U\setminus B$. The family $\mathcal D_C=\{D\in\mathcal D:D\subseteq C\}$ is an intersection-closed family on four points containing $\varnothing$. If $i$ appears in this local family, then $D_i$ is contained in one of its members. Thus $D_i$ lies in $\mathcal D_C$ and agrees with the local intersection. Any global twin lies in $D_i\subseteq C$ and is supported locally. Hence the local and global weights agree at every supported coordinate. Each locally absent coordinate contributes the positive balance $|\mathcal D_C|$, so replacing its local weight one by its global weight preserves the inequality.

It remains to check the four-point inequality. Code a subset by its four-bit mask and a family by the 16-bit mask of its members. Enumerate the $2^{15}$ masks with the empty subset present. Discard a mask if two present subsets have an absent intersection. For each remaining family compute the four principal intersections, weights and balances, where $b_i=|\mathcal D_C|-2|\{D\in\mathcal D_C:i\in D\}|$. The weighted sum is nonnegative for all 4,542 remaining families. A second formulation uses the bit columns $s_i$ of subsets containing $i$. Membership $j\in D_i$ means $s_i\subseteq s_j$ for $s_i\ne0$, and two supported columns are twins precisely when they are identical. [Exact Python replay](VerifyWeights.py) · [Mathlib-only Lean proof of the full upper bound](UniversalThreeWeights.lean)

For the matching lower bound use $U=\{0,1,2,3,4\}$, $B=\{4\}$ and $\mathcal F=\{U,\{0,4\},\{4\}\}$. Its four balances are $(1,-1,-1,-1)$. Thus $w_0\ge w_1+w_2+w_3$, forcing spread at least three. [Lean optimality witness](OptimalThree.lean)

Multiplying each fiber inequality by any nonnegative coefficient $c(B)$ and summing over $B$ shows that some coordinate satisfies Phan's inequality. In particular one may use $c(B)=\prod_{j\in B}x_j$ for $x_j\ge0$. [Lean weighted transfer](WeightedTransfer.lean)

## A five-point obstruction

The same two statistics, principal-intersection size and number of twins, cannot determine universal positive weights on five-point fibers. Use the intersection-closed family of masks
$$0,4,8,16,17,18,19,22,23,26,27,30,31.$$
The principal intersections for bits zero through four are $17,18,4,8,16$. Their balances are $(3,-3,3,3,-7)$. The first two coordinates have identical type and their contributions cancel. The other three also have identical type, and their balances sum to $-1$. Every positive weighting depending only on those two statistics fails on this fiber. Adding one common coordinate to all sets in the complementary union-closed family realizes the example at $m=1$. [Lean five-point obstruction](FiveObstruction.lean)

For a single window, assign its positive-balance coordinates the largest weight and its negative-balance coordinates the smallest. The least feasible spread is the larger of one and total deficit divided by total surplus, when the surplus is positive. Exact enumeration gives worst-case single-window spreads $1,1,2,3,14/3$ in dimensions one through five. At five points this concerns one window at a time. [Exact single-window enumeration](SingleWindow.cpp)

For the independent-coefficient variant with all coatoms present, the universal inequality fails from codimension six onward. [A simultaneous counterexample](CoefficientObstruction.md)

In codimension five, the inequality for arbitrary coefficients also holds when there is a unique missing coatom, or when precisely two coatoms are missing and the two coordinates occur together in every member. [One missing coatom](OneMissing.md) · [Two twin coordinates](TwinCoatoms.md)

The subsequent direct Lean proof gives the inequality for all four two-missing configurations, including disjoint forced partners, a shared partner, a chain, and a two-cycle. [Proof and weights](TwoMissing.md) · [Exact standalone child proof](proofs/mo-514705.R1.H2.R1.H2.R1.H2.R2.H1.R1.H1.lean)
