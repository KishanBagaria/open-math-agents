# The least coordinate score under a prescribed implication

Fix a finite universe $U$, a coordinate $a$, a set $K\subseteq U$ containing $a$, and $S\subseteq U\setminus\{a\}$. Consider intersection-closed families $D\subseteq 2^U$ that contain the empty set and the singleton rows indexed by $S$, and in which every row containing $a$ contains all of $K$. The score on $W\subseteq U$ counts the rows contained in $W$ that omit $a$, minus those contained in $W$ that contain $a$.

The minimum score is

$$1+|S\cap W|-\mathbf 1_{K\subseteq W} 2^{|W|-|K|}.$$

One family attains all these minima simultaneously, for every choice of windows. Take

$$D_*=\{\varnothing\}\ \cup\ \{\{i\}:i\in S\}\ \cup\ \{X:K\subseteq X\subseteq U\}.$$

Intersecting a specified singleton with any row gives either that singleton or the empty set. Two rows containing $K$ have intersection containing $K$. In each window every admissible family has at least the indicated empty and singleton rows omitting $a$, while its rows containing $a$ all lie in the interval from $K$ to $W$. Both bounds are equalities for $D_*$. If $|K|\ge2$, the singleton rows of $D_*$ are exactly those indexed by $S$.

## Weighted layers and sharpness for a forced pair

For any nonnegative window coefficients $c_W$, the same family minimizes the weighted sum of scores. In codimension five, take all five-element windows containing $a$, and let $K=\{a,b\}$ with $a\ne b$. Write $M_A=\sum_{W\supseteq A}c_W$. The exact lower envelope for this coordinate is

$$M_{\{a\}}+\sum_{i\in S} M_{\{a,i\}}-8 M_{\{a,b\}}.$$

The formula allows the singleton at $b$ to be absent. The coefficients may come from products on the complementary layer, or may be independently chosen for each window.

For $|U|=n\ge d\ge2$, give all $d$-element windows containing $a$ equal weight 1. Each other element belongs to exactly $\binom{n-2}{d-2}$ such windows, so the minimum equals

$$\binom{n-2}{d-2}\left(\frac{n-1}{d-1}+|S|-2^{d-2}\right).$$

In particular the five-element minimum is $\binom{n-2}{3}(n-33+4|S|)/4$. The threshold $n-1+4|S|\ge32$ is necessary and sufficient to guarantee the inequality **at the designated coordinate** from the prescribed pair and singleton data under uniform weights.

For the additional hypothesis in Phan’s problem that each nonempty original row has at least three elements, restrict the complementary family to row sizes at most $n-3$. This retains intersection closure, the empty row and all prescribed singleton rows whenever $n\ge4$. All $d$-window scores are preserved when $n\ge d+3$. Taking complements then gives an admissible union-closed family attaining the minimum. For example, at $n=8,d=5,S=\varnothing$ the designated coordinate has total score $35-8\cdot20=-125$. Other coordinates can satisfy Phan’s conjecture. The example identifies the limit of an argument for one specified coordinate.

The accompanying Lean file proves intersection closure, exact window scores, and simultaneous minimality for arbitrary nonnegative real weights. The counting specialization and truncation above follow directly from these statements. [Phan's problem](https://mathoverflow.net/questions/514705) · [Project reduction](https://github.com/lefttosolve2/open-math-agents/pull/219330)
