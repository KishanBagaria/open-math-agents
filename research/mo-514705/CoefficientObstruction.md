# A six-point threshold for independent coefficients in Phan's inequality

For a union-closed family $\mathcal F$ on $U$ with $U\in\mathcal F$, put $d=|U|-m$. Suppose $\mathcal F$ contains every coatom $U\setminus\{i\}$. If the coefficients of the degree-$m$ monomials may be chosen independently, the conclusion of Phan's inequality holds in every such family when $1\le d\le5$. For every $d\ge6$ it can fail at **every** coordinate simultaneously. At $d=6$ one explicit example has 31 coordinates and 528 sets, with just 31 nonzero coefficients.

Phan's original question prescribes coefficients $c(B)=\prod_{i\in B}x_i$ for a single nonnegative vector $x$. The construction below uses independent zero-one coefficients. It rules out proving the original inequality in general by first proving this stronger assertion. It also rules out even a nonzero nonnegative averaging vector chosen once for the family and required to work for every product vector $x$. Indeed, choosing $x$ to be the indicator of an $m$-set isolates that one monomial. [Original question](https://mathoverflow.net/questions/514705)

## Five points

For $B\subseteq U$ of size $m$, write $C=U\setminus B$. The complements of members containing $B$ form an intersection-closed family $L$ of subsets of $C$, containing the empty set and every singleton. The sum over $i\in C$ of the coordinate balances is $\sum_{S\in L}(d-2|S|)$. A nonnegative sum for each $C$ suffices, by summing first against arbitrary nonnegative $c(B)$ and then averaging over the coordinates.

For $d=5$, let $a,b,c$ be the numbers of four-, three-, and two-element members. The sum is at least $15+c-b-3a$, allowing for the possible full five-set. Count pair–triple incidences. A present pair lies in at most three triples, and an absent pair lies in at most one because the intersection of two distinct triples containing that pair is the pair. Thus $3b\le10+2c$. Distinct pairs of four-sets yield distinct three-set intersections, so $b\ge\binom a2$. For $0\le a\le5$, $6a\le20+\binom a2\le20+b$. These give $3a+b\le15+c$. For smaller $d$, taking the product with a full Boolean cube on $5-d$ points multiplies the uniform balance by $2^{5-d}$. This establishes the inequality through five. The distinction between the five- and six-point coatom families is established in the literature on Frankl-complete families. The translated construction below realizes the bad six-point balances simultaneously at every coordinate of a single system of monomial coefficients. [Bruhn and Schaudt, §5](https://www.uni-ulm.de/fileadmin/website_uni_ulm/mawi.inst.081/Henning/UCSurvey.pdf) · [Coatom examples in the Picard–FC setting](https://mathdiscoveries.org/results/frankl-union-closed)

The project's previously merged reduction already proves the codimension-five all-coatoms case for the original problem. [Earlier merged reduction](https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/mo-514705.R1.H2.R1.H2.R1.H2.R2.lean)

## The 31-point failure

Take $U=\mathbb Z/31$ and $C=\{0,1,3,8,12,18\}$. Every nonzero residue occurs exactly once among the 30 ordered differences of distinct points of $C$. Hence any two different translates $C_j=C+j$ intersect in one point.

On $C_j$ take the family $L_j$ consisting of $\varnothing$, its six singleton subsets, and all 16 subsets containing $\{j,j+1\}$. It is intersection-closed. The union $\mathcal D=\bigcup_j L_j$ remains intersection-closed because members from different windows intersect in at most one point. Also $\{D\in\mathcal D:D\subseteq C_j\}=L_j$. Thus the complementary family $\mathcal F=\{U\setminus D:D\in\mathcal D\}$ is union-closed and contains $U$ and all coatoms. It has $1+31+31\cdot16=528$ members.

Set $m=25$. Give $B=U\setminus C_j$ coefficient one for every $j$, and all other 25-sets coefficient zero. In a selected window the coordinate balance is $23-2\cdot17=-11$ at each point in its mandatory pair, and $23-2\cdot9=5$ at each of its four other points. Every coordinate belongs to two mandatory pairs and to four other window positions. Its total right side minus left side in the independent-coefficient inequality is therefore
$$2(-11)+4(5)=-2.$$
This gives a strict failure at all 31 coordinates. The exact verifier constructs the original union-closed family, checks closure, and evaluates both sides through the original incidence counts. [Independent verifier](Sidon.py)

## Propagation to every larger codimension

For $d\ge6$, take the empty set, all $d$ singletons, and every subset of a $d$-point window containing a fixed mandatory pair. Each mandatory point has balance $d-1-2^{d-2}$ and each free point has balance $d-1$. Their sum is $d(d-1)-2^{d-1}<0$.

For any $N\ge2^d$, take $d$ positions $1,2,4,\ldots,2^{d-1}$ in $\mathbb Z/N$. Their positive integer differences are distinct: the two-adic valuation of $2^b-2^a$ determines $a$, and then the difference determines $b$. All positive differences are less than $N/2$, so their signs remain distinct modulo $N$. Different translated windows therefore meet in at most one point. Place a translated copy of this family on each window. Take complements and put coefficient one on exactly the $N$ window complements as above. Every global coordinate sees each of the $d$ local positions exactly once. Its score is the strictly negative local total, proving the result for every $d\ge6$ and $m=N-d$ in this range. [Lean cyclic packing and negative excess](CyclicPowers.lean)

## What happens for actual products on the same 31 points

The constructed family satisfies Phan's original inequality for **every** nonnegative vector $x$. In fact let $T=\sum_{|B|=25}\prod_{i\in B}x_i$. Some coordinate has right side minus left side at least $2T/93$.

For a six-set $C'$ put $u(C')=\prod_{i\notin C'}x_i$. Call the 31 translated windows selected. Let $A$ be their total mass and $G$ the mass of the other windows, so $T=A+G$. In any six-set, the empty set and its six singletons have total balance $30$. For each $j$ whose mandatory pair is contained in $C'$, let $t=|C'\cap C_j|$. The non-singleton members contributed by this block are its subsets of the intersection that contain the pair. Their total contribution to the uniform balance is $2^{t-2}(4-t)$. Contributions for different blocks are disjoint, since two blocks share only one point. For unselected $C'$, $t\le5$ for every block, and at most one block can have $t=5$. The values for $t=2,3,4,5$ are $2,2,0,-8$. Every unselected window therefore has uniform balance at least $22$. Also every individual coordinate has balance at least $-26$ in every window: among sets not containing that coordinate are the empty set and the other five singletons, while at most 32 subsets contain it. A coordinate outside the window contributes zero.

If $A\le8G$, the largest coordinate excess is at least the average $(22G-2A)/31\ge2T/93$. Otherwise take two distinct selected windows $P,Q$. Swap one point of $P\setminus Q$ with one of $Q\setminus P$, choosing deterministically using the ambient order. The resulting six-sets $P',Q'$ are unselected. Each differs by one exchange from a unique selected window, because distinct selected windows differ by five exchanges. Thus the map from ordered pairs $(P,Q)$ to $(P',Q')$ is injective. Products satisfy $u(P)u(Q)=u(P')u(Q')$, including when some $x_i$ vanish. Summing gives
$$A^2-\sum_{P\ {\rm selected}}u(P)^2\le G^2.$$
With $M=\max_{P\ {\rm selected}}u(P)$, this implies $A(A-M)\le G^2$ and $M\ge T(1-G/A)>7T/8$. A free coordinate of a maximizing window has total excess at least $5M-26(T-M)\ge9T/8$. This proves the stated lower bound in both cases. [Lean product-preserving exchange and coordinate identity](ProductWeights31.lean) · [Lean verification of the scalar implication](Margin.lean) · [Exhaustive margin check](CheckMargins.cpp)

The finite counterexample, including the original coefficient sums and their exact value at all 31 coordinates, is checked in Lean with an independent proof that the indicator coefficients do not factor as one product vector. [Standalone Lean counterexample](ArbitraryLayer31.lean)
