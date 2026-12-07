# One forced coatom at codimension five

Let F be a union-closed family of subsets of a finite set U, with U in F and |U| = m + 5. Call b a forced coatom coordinate if U minus b belongs to F and there is a different a in U for which every member missing a also misses b. When exactly one coordinate has that property, Phan’s inequality holds. The result allows an independently chosen nonnegative real coefficient c(B) on every m-subset B. A coordinate k satisfies

```text
sum over A in F missing k,    sum over m-subsets B of A,           c(B)
  ≤
sum over A in F containing k, sum over m-subsets B of A minus k,   c(B).
```

The proof supplies a single set of nonnegative coordinate weights before the coefficients c(B) are chosen. The resulting witness k can depend on the coefficients. Multiplicative c(B) gives the original inequality.

In the family of complements, closed under intersections, form the least row containing each active site. A large maximal such row gives a coordinate with nonnegative score in every five-point window. In the remaining case, collapse sites that always occur together. Every representative either has its entire fiber as a row, or is a source with singleton fiber, forces b, and forms a two-point row with b. In any window containing a row through a representative, that representative’s full fiber lies in the window. Taking the image of each row under the representative map therefore preserves both closure under intersections and the scores of visible representatives. Rows and their inverse images correspond exactly.

Assign weight 23 to a source and 6 to b. At the other representatives with a fiber row, assign 11 when that fiber together with b is also a row and 12 otherwise. Only representatives receive weight. When a representative is invisible in a window its column is empty, giving a nonnegative score. On the visible representatives, all 91 possible five-point role arrangements are verified by 92 integer linear certificates. One set-membership split accounts for the extra certificate. Summing against nonnegative c(B) finishes the proof.

The standalone file is `OneForcedCoatom.lean`. Its main theorem is `OMA.CommonSink.single_forced_coatom`. `PackOne.py` generates the exact H4 proof and the amended parent; use `lint`, `parent`, `child`, and `audit` as successive arguments. The previous exact H1 and H3 statements remain byte-identical. The H2 residual allows two through six forced coatoms alongside the previous rank restrictions.
