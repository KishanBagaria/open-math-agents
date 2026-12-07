# A uniform upper bound for the first division

Let $D$ be the decimal digit length of a positive seed, and let $W$ be its first division index, numbered from zero. Put

$$
C(D)=2\max(10^{433},10^{146}D).
$$

The digit length at the first division is at most $C(D)$, and

$$
D+W\lfloor\log_{10}D\rfloor\le C(D).
$$

Consequently $W=O(D/\log D)$ as $D$ tends to infinity. The constants arise from the three-scale construction in the [proof of first division](FirstDivision.md).

For $D\ge2$, choose the smallest integer $r\ge3$ with $D<10^{144r-1}$. At the three consecutive scales $144r-1$, $144r$, and $144r+1$, the same arithmetic-progression construction produces a divisible trial state of length at most $2\cdot10^{144r+1}$. All size inequalities hold already for $r=3$. If $r=3$, the bound is $2\cdot10^{433}$. Otherwise minimality gives $10^{144(r-1)-1}\le D$, so the bound is at most $2\cdot10^{146}D$. A one-digit seed divides immediately.

Since trial digit counts never decrease, every multiplier is at least $D$. Multiplication by $D$ adds at least $\lfloor\log_{10}D\rfloor$ decimal places. The divisible trial index $i$ that the preceding construction produces therefore satisfies $D+i\lfloor\log_{10}D\rfloor\le C(D)$. The first divisible trial index $W$ satisfies $W\le i$ and its state has no more digits. Until index $W$, the original trajectory and the trial trajectory agree term for term.

The file Quantitative.lean builds on the standalone first-division proof compiled as module Direct. Its theorem bounded_wait gives the simultaneous inequalities for a divisible trial state. Minimality of $W$ gives the displayed bound for the original first division.
