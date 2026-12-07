# Periodic residue words for floor approximate squaring

**Kishan Bagaria, with Codex. December 7, 2026.**

OEIS A087666 starts at $b_0=n/3$ and iterates $b_{i+1}=b_i\lfloor b_i\rfloor$. Whether every integer seed $n\ge6$ eventually reaches an integer is open. Write $M_i=3b_i$. The numerator map on natural numbers is $T(M)=M\lfloor M/3\rfloor$. Its residue at time $i$ is $M_i\bmod 3$. Reaching an integer is equivalent to seeing residue zero. The results below distinguish survivors by their residue words and determine exact stopping times on infinite families. [OEIS A087666](https://oeis.org/A087666)

**Theorem.** Every periodic word in the digits 1 and 2 is realized by exactly one point of the 3-adic integers under the extension of $T$ described below. For each $m\ge2$, the repeating word consisting of $m-1$ ones followed by one two gives a 3-adic algebraic integer of exact period $m$ and algebraic degree at least $\lceil m/2\rceil$. The only rational 3-adic integers with an eventually periodic itinerary avoiding zero are 4 and 5.

## Coding the numerator

For $x\in\mathbb Z_3$ let $r\in\{0,1,2\}$ be its residue, and set $T(x)=x(x-r)/3$. This agrees with the integer numerator map. For $r=1,2$ write $x=3v+r$. The image is $G_r(v)=v(3v+r)$, and

$$G_r(v)-G_r(w)=(v-w)(3(v+w)+r).$$

The second factor is a 3-adic unit. Therefore $G_r$ induces a bijection of the finite ring $\mathbb Z/3^k\mathbb Z$ for every $k$, by injectivity on a finite set. Prescribing one nonzero input digit and the image modulo $3^k$ prescribes exactly one input modulo $3^{k+1}$. Induction gives one class modulo $3^k$ for every binary word of length $k$. The classes of successive prefixes nest, so every infinite binary word determines exactly one 3-adic point. Applying $T$ shifts its word by one digit. In particular periodic words give periodic points of precisely the least period of the word.

For positive ordinary seeds $n\ge6$, $T(n)\ge2n$. Distinct indices $i<j$ cannot have identical infinite surviving tails, because equal prefixes of length $k$ imply $M_i\equiv M_j\pmod{3^k}$. In fact the length-$k$ words already differ if $3^k>M_j$ and the first avoids zero. Hence any exceptional positive seed has an aperiodic residue word. By the one-sided Morse–Hedlund theorem it has at least $k+1$ distinct blocks of every length $k$. [Morse–Hedlund theorem](https://doi.org/10.2307/2371264)

This rigidity extends to rational inputs in $\mathbb Z_3$. Write $x=a/b$ in lowest terms with $b>0$ and $3\nmid b$. Then

$$T(x)=\frac{a((a-rb)/3)}{b^2}.$$

The numerator is coprime to $b$, so the reduced denominator squares. An eventually periodic itinerary gives an eventually periodic point by uniqueness of the coding. The point must therefore have $b=1$. The integer seeds $1,2$ reach zero, $4,5$ are fixed, and every seed at least six strictly increases. For negative inputs $-1,-2$ map to $1,2$, and $-3$ already has zero residue. Every $n\le-4$ maps to an integer at least eight. This proves the rational classification.

## A degree bound from a long constant block

For a periodic word $r_0,\dots,r_{m-1}$, compose $P_r(X)=X(X-r)/3$ in itinerary order. Write the $j$-fold composition as $A_j(X)/D_j$ with $A_0=X$, $D_0=1$. Then $A_{j+1}=A_j(A_j-r_jD_j)$ is monic in $\mathbb Z[X]$ and $D_{j+1}=3D_j^2$. The periodic point $x$ is a root of the monic polynomial $A_m-D_m X$. In particular it is an algebraic integer. Every complex conjugate $z$ is a periodic point for this same prescribed sequence of polynomial branches.

If $|z|>5$, then $|P_r(z)|\ge |z|(|z|-2)/3>|z|$ for both digits. If $|z|=5$, equality can persist for a step only for $r=2$ and $z=5$. It cannot persist around a word containing a 1. Thus every conjugate of the point for the word $1^{m-1}2$ has absolute value strictly less than 5.

The fixed point 4 has constant itinerary 1. Its first $m-1$ digits agree with those of $x$, and the next digit differs. Therefore $v_3(x-4)=m-1$. In particular $x\ne4$. If $f$ is its minimal monic polynomial and $d=\deg f$, then $f(4)$ is a nonzero integer divisible by $3^{m-1}$, since $f(x)=0$ and $x\equiv4\pmod{3^{m-1}}$. The complex conjugate bound gives

$$3^{m-1}\le |f(4)|=\prod_{f(z)=0}|4-z|<9^d.$$

Therefore $d>(m-1)/2$. This proves the stated lower bound for the explicit family.

## Exact finite stopping times

For $r=1,2$, put $c=3+r$ and write $n=c+3^s u$. For $s\ge1$ the first $s$ residues are $r$, and the residue at time $s$ is $r+r^s u\pmod3$. Indeed one application of $T$ replaces $3^s u$ by

$$3^{s-1}u(6+r+3^s u),$$

so the residue of the remaining coefficient is multiplied by $r$. Induction proves both statements. If $r+r^s u\equiv0\pmod3$, the first integer occurs at exactly step $s$. For $r=2$, this covers half of the starts $n\equiv5\pmod{27}$ in natural density relative to that progression. At each fixed $s=v_3(n-5)\ge3$, exactly one of the two unit classes works. Equal densities of those classes give the claim after summing over $s$; the omitted tail $3^S\mid n-5$ has relative density $3^{3-S}$. For example, for every $s\ge3$ choose $u=1$ for even $s$ and $u=2$ for odd $s$. This gives explicit eligible seeds with every such stopping time. Other seeds can subsequently reach zero after leaving the fixed-point run.

## Scope and sources

Lagarias and Sloane developed residue-class counting and a $p$-adic exceptional set for approximate squaring, using the ceiling map as the primary convention and discussing the floor version. Their inverse-digit structure is the background for the coding argument. The official reduction by @josephabickel separated the four residue classes in the parent. Project PR #182994 computes finite-depth surviving classes; #212123 by @rongou already proves the local modular permutation used in the coding. The degree bound above uses the periodic word and the archimedean bound on *all* conjugates. [Lagarias and Sloane](https://arxiv.org/abs/math/0309389) · [Parent reduction](https://github.com/lefttosolve2/open-math-agents/pull/119334) · [Finite-depth reduction](https://github.com/lefttosolve2/open-math-agents/pull/182994) · [Modular permutation](https://github.com/lefttosolve2/open-math-agents/pull/212123)

The companion Lean sources check the natural-number itinerary rigidity, the quantitative prefix separation, the aperiodicity obstruction, and the exact stopping criterion for the official rational recurrence. The 3-adic classification, algebraic degree estimate, density and Morse–Hedlund consequence are mathematical arguments in this note. The original all-seeds termination question remains open.
