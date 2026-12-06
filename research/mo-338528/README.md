# Oscillation and upper growth for integer graphs with no three collinear points

Let \(f(n)\) be integer valued, with no three points \((n,f(n))\) collinear. Write \(s_n=f(n)/n\) for \(n\ge1\). Each level of the projection \(qf(n)-pn\) is attained at most twice when \(q\) is a positive integer and \(p\) is an integer.

**Theorem 1.** If \(f\) is nonnegative, there are arbitrarily large \(n\) with \(30 f(n)>31 n\). This applies to the greedy sequence A236266. An earlier result gives \(\limsup f(n)/n\ge469/468\) for this sequence. [Previous proof](https://github.com/lefttosolve2/open-math-agents/pull/160660) · [OEIS](https://oeis.org/A236266)

### A harmonic sum argument

For \(0<s<1\), \(s\ne1/2\), put \(x=|2s-1|\). Then
\[
  \frac1s+\frac1{1-s}=\frac4{1-x^2}\ge4+4x^2,
  \qquad
  4x^2+\frac1{8x}\ge\frac34 .
\]
The second inequality follows by expanding \((x-1/4)^2(x+1/2)\ge0\). Thus the sum of the first two reciprocals and \(1/(8|2s-1|)\) is at least \(19/4\).

For \(1<s\le31/30\), the corresponding estimate is
\[
  \frac1s+\frac{11}{90(s-1)}+\frac1{8(2s-1)}
  \ \ge\ \frac{30}{31}+\frac{11}{3}+\frac{15}{128}
  \ >\ \frac{19}{4}.
\]
The rightmost difference equals \(19/11904\).

Suppose \(0\le s_n\le31/30\) from some index onward. Apart from finitely many initial indices and at most six indices with \(f(n)=0\), \(f(n)=n\), or \(2f(n)=n\), the two estimates apply. Divide them by \(n\) and sum through \(N\). Writing \(H_N=\sum_{j=1}^N1/j\), the left side gives \((19/4)H_N-O(1)\). For the terms on the right use the multiplicity-two bound separately for the following positive integers:
 
- The values \(f(n)\) contribute at most \(2H_{2N}\).
- The values \(n-f(n)>0\) contribute at most \(2H_{2N}\).
- The values \(f(n)-n>0\) contribute at most \((11/90)2H_{2N}\).
- The nonzero absolute values \(|2f(n)-n|\) have multiplicity at most four and contribute at most \((1/8)4H_{2N}\).

All values in these sums are at most \(2N\) on the indices under consideration. Since \(H_{2N}\le H_N+1\), we obtain
\[
  \tfrac{19}4 H_N-O(1)
    \le (2+2+\tfrac{11}{45}+\tfrac12)H_{2N}
    =\tfrac{427}{90}H_N+O(1).
\]
The coefficients differ by \(1/180>0\), contradicting the divergence of the harmonic series.

### Angular concentration

**Theorem 2.** For integers \(K,T\ge1\), any integer \(a\), and any such graph, at most \(6T+2\) indices \(1\le n\le KT\) satisfy
\[
  \frac a{K^2}\le s_n\le\frac{a+1}{K^2}.
\]

Group the \(K+1\) residues \(ja\bmod K^2\), \(0\le j\le K\), into \(K\) intervals of \(K\) consecutive integers. A collision gives \(1\le q\le K\) and an integer \(p\) with \(|qa-pK^2|<K\). For every admissible \(n\), the identity
\[
  K^2(qf(n)-pn)=q(K^2f(n)-an)+(qa-pK^2)n
\]
places the integral projection between \(-T\) and \(2T\). At most two points occupy each of the \(3T+1\) levels. The standalone Lean 4.33.1 theorem `OMA.Angular.angular_count` proves this bound for every \(a,K,T\) and the actual determinant condition. The order of this finite bound also follows from known lattice-width/area inequalities for convex sets. [Earlier geometric result](https://mathoverflow.net/questions/492579/)

### Separation between upper and lower slopes

**Theorem 3.** If both limiting extremes are finite, then
\[
 \limsup_{n\to\infty}s_n-\liminf_{n\to\infty}s_n
 \ \ge\ \frac{1+\sqrt{1+8/3888}}4\ >\ \frac{2001}{4000}.
\]

Consider an interval of width \(w<1\) that contains all sufficiently late slopes. If it lies in \([j,j+1]\), the graph \(f(n)-jn\) is eventually nonnegative with slopes at most one. Choose an integer \(M\) after the exceptions. The nonnegative graph \(h(k)=f(k+M)-j(k+M)\) has no three collinear points, since the shear and horizontal translation preserve collinearity. On this graph \(h(k)\le k+M\). Theorem 1 gives arbitrarily large \(k\) with \(30h(k)>31k\), which contradicts \(k>30M\). Thus the interval contains an integer \(j\), and subtracting \(jn\) puts its endpoints at \(-A,B\), with \(A,B\ge0\) and \(w=A+B\). If \(w=0\) the resulting graph eventually lies on a line, so take \(w>0\).

Choose \(K=36\) and \(\varepsilon=1/K^2\). Any closed interval of width \(\varepsilon\) is contained in the union of two adjacent closed bins from Theorem 2. Take \(T=\lceil N/K\rceil\). Theorem 2 bounds one bin by \(6N/K+8\), so the union of the two endpoint intervals of width \(\varepsilon\) contains at most \(24N/K+32\) indices through \(N\). Partial summation shows that their total weight under weights \(1/n\) is at most \((24/K)H_N+O(1)\). Explicitly, \(A(X)\le cX+C\) implies \(\sum_{n\le N}1_E(n)/n=A(N)/N+\sum_{n<N}A(n)/(n(n+1))\le cH_N+O(1)\).

Write \(t_n=s_n-j\), and omit the at most two zero values and finite initial exceptions. For a positive \(t_n\) assign weight \(B/t_n\), and for a negative \(t_n\) assign \(A/|t_n|\). Both weights are at least one. Outside the two endpoint intervals each is at least \(1+\varepsilon/w\), since the distance to the endpoint on the same side is at least \(\varepsilon\) and \(|t_n|\le w\). After multiplication by \(1/n\), the total weight across the two signs is at most \(2(A+B)H_N+O(1)\), because an intercept of either fixed sign and magnitude \(h\) occurs at most twice, and \(1\le h\le wn\le N\) throughout the tail. It follows that
\[
 2w\ge1+\frac{\varepsilon}{w}(1-24/K),
 \qquad w(2w-1)\ge1/3888.
\]
When the span of the two finite limiting extremes is at least one, the asserted bound holds immediately. Otherwise let \(a=\liminf s_n\), \(b=\limsup s_n\). For every sufficiently small \(\delta>0\), the interval \([a-\delta,b+\delta]\) contains all sufficiently late slopes and has width below one. Letting \(\delta\downarrow0\) yields the bound on \(b-a\). For the strict rational comparison, \((2001/4000)(2(2001/4000)-1)=2001/8000000<1/3888\). The original question of whether every height occurs exactly twice in A236266 remains open. [MathOverflow question](https://mathoverflow.net/questions/338528)


### Verification

The standalone Lean source proves Theorem 1 and Theorem 2. Its natural-number infimum is implemented directly in Lean core. The theorem `least_spec` proves the selected value satisfies the predicate and that all smaller values fail it. The recursive definition `greedy` then agrees with the least-height definition of A236266. The final theorem `greedy_above` specializes the general growth proof to this recursion. The companion `A236266Official.lean` proves the same theorem directly for the project's declaration `OMA.S_mo_338528.u` using Mathlib's `Nat.sInf_mem`. We compiled the upstream statement under its checker module name `OMAStatements.S_mo_338528`, replacing its umbrella import with `Mathlib.Order.Lattice.Nat` and `Mathlib.Data.Set.Card`. All declarations and proofs in the upstream source are byte-for-byte identical after the imports. The upstream statement file has Git blob ID `be3636b385dc9b8dafb8128d5b63b0108d18b2fd`. [Upstream statement](https://github.com/lefttosolve2/open-math-agents/blob/a92c1639e8243ec2e3f35508775c88b80df81f49/statements/mo-338528.lean)

Lean's kernel checker replayed both proof modules. The axiom reports `Audit.lean` and `AuditOfficial.lean` list only `propext`, `Classical.choice`, and `Quot.sound` for the upper-growth results, angular bound and least-value specification. Theorem 3 has the mathematical proof above.
