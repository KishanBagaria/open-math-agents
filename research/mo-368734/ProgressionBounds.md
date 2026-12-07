# What arithmetic progressions can force in the three-period sieve

Let $f(X)=X^5+3$, and call a prime eligible if $p\not\equiv1\pmod5$. In any reduced arithmetic progression compatible with eligibility, there is a natural density, relative to its eligible primes, of primes for which $f$ has no points of periods $1,2,3$. This density lies between $0.1448660681553613\ldots$ and $0.1738392848716964\ldots$. Both endpoints are attained by suitable progressions. In particular the three-period obstruction allows infinitely many candidates in every eligible progression, and full-cycle primes have relative upper density at most the upper endpoint there. A full cycle can still be prevented by longer periods.

The premise is the joint splitting-field group $G=S_5\times(C_2\wr S_{10})\times(C_3\wr S_{40})\times C_4$ proved in the two companion notes. For a modulus $m$, its cyclotomic field intersects this splitting field in an abelian extension of the rationals. Fixing an arithmetic progression and an eligible residue modulo five therefore allows a union of cosets of the commutator subgroup inside $G$. Conditional Chebotarev makes the elements in this allowed subset equidistributed. More explicitly, in the compositum with $\mathbb Q(\zeta_{\mathrm{lcm}(m,5)})$, a prescribed cyclotomic automorphism has equally many lifts over each compatible restriction to the splitting field. Each coset imposes on the three point actions a permutation sign in each factor and a total decoration in each nontrivial wreath product. The separate intersection may correlate these choices, but a fixed full abelianization coset is a direct product of the three relevant fibers. This reduces the desired fraction to a weighted average of products of three finite group proportions. [Chebotarev density theorem](https://websites.math.leidenuniv.nl/algebra/chebotarev.pdf)

For $C_s\wr S_r$ write $e\in\{0,1\}$ for permutation parity and $c\in\mathbb Z/s$ for total decoration. Pairs $(r,s)$ are $(5,1),(10,2),(40,3)$. These invariants give the full abelianization: all unit-coordinate decorations are conjugate and $S_r$ has abelianization $C_2$. A block supplies rational points precisely when it is fixed with decoration zero. To exclude these blocks define

$$
P_l(e)=\begin{cases}l!/2&l\ge2,\\ [e=0]&l\le1,\end{cases}
\qquad T_l(c)=\begin{cases}s^{l-1}&l\ge1,\\ [c=0]&l=0.\end{cases}
$$

By inclusion-exclusion the proportion of clean elements in the fiber is

$$
B_{r,s}(e,c)=\frac{2}{r!s^{r-1}}
\sum_{j=0}^r(-1)^j\binom rj P_{r-j}(e)T_{r-j}(c).
$$

Indeed, after fixing $j$ prescribed blocks with decoration zero, the other $r-j$ positions carry exactly the prescribed sign and total decoration. The two reported endpoints are respectively the products of the minimum and maximum values of this formula within each of the three factors. The file `ProgressionBounds.py` prints their exact rational values. For the first two factors their intervals are $[1/3,2/5]$ and $[7043131/11612160,6260561/10321920]$.

For an exact expression for a particular progression $a\pmod m$, put $M=\mathrm{lcm}(m,5)$, $A=\{b\in(\mathbb Z/M)^\times:b\equiv a\pmod m,\ b\not\equiv1\pmod5\}$, and let $E$ be the intersection of the splitting field with $\mathbb Q(\zeta_M)$. Assume $A$ is nonempty. For each $b\in A$ let $T_b$ be the set of elements of $G^{\mathrm{ab}}$ restricting to $\zeta_M\mapsto\zeta_M^b$ on $E$. Write $(e_s(t),c_s(t))$ for the sign and total decoration of the factor having order-$s$ decorations. The conditional density is exactly

$$
\frac{1}{|A|}\sum_{b\in A}\frac1{|T_b|}
\sum_{t\in T_b}B_{5,1}(e_1(t),0)B_{10,2}(e_2(t),c_2(t))B_{40,3}(e_3(t),c_3(t)).
$$

All compatible residue classes $b$ have equal prime density, and the compatible group elements over each fixed $b$ likewise have equal weight. This gives the expression without requiring an explicit conductor for the maximal abelian subfield.

For sharpness take the maximal abelian subfield of the splitting field. By Kronecker–Weber it lies inside a cyclotomic field. Every element of its Galois group extends to an automorphism of that cyclotomic field. Hence a reduced arithmetic progression modulo its conductor can impose any chosen full abelianization coset, including an eligible fifth-root action and independently the minimizing or maximizing fibers at all three periods. [Sutherland, Theorem 20.1, the Kronecker–Weber theorem](https://math.mit.edu/classes/18.785/2021fa/LectureNotes20.pdf)
