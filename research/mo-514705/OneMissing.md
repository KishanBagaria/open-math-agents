# A unique missing coatom at codimension five

Let `F` be a finite union-closed family with greatest member `U`, where `|U|=m+5`. Suppose that `U\{a}` is the unique coatom of `U` absent from `F`. For every nonnegative real coefficient system `c(B)` on the rank-`m` sets there is a coordinate `k∈U` such that
```
∑_{A∈F, k∈A} ∑_{B⊆A\{k}, |B|=m} c(B)  ≥  ∑_{A∈F, k∉A} ∑_{B⊆A, |B|=m} c(B).
```
The Phan weight is the special case `c(B)=∏_{i∈B}x_i`. The theorem places no lower bound on the size of nonempty family members. The previous all-coatoms theorem is due to JJYYY-JJY. The layer transposition occurs in the earlier Phan reductions. [MathOverflow problem](https://mathoverflow.net/questions/514705) · [Merged all-coatoms proof](https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/mo-514705.R1.H2.R1.H2.R1.H2.R2.lean).

Take complements relative to `U` to get an intersection-closed family `D` containing ∅ and each singleton except `{a}`. There is a fixed partner `b≠a` such that every member containing `a` contains `b`. If `a` occurs, intersect all members containing it. This intersection has at least two elements and any other element is a suitable partner. If it never occurs, any other element suffices.

Give `a,b` weight 2 and every other coordinate weight 3. For a fixed `m`-set `B⊆U`, take the subfamily of `D` contained in the five-point window `U\B`. Its signed score is the sum over pairs `(T,i)`, with `T` in that subfamily and `i` in the window, of the weight of `i` with a negative sign for membership and positive sign otherwise. This score is nonnegative. The single weight vector works for all windows. Transposing the sums by `B` now gives a nonnegative weighted sum of coordinate excesses, so at least one coordinate has nonnegative excess.

For the local assertion write `v_S` for membership of each of the 32 subsets of the window. The proof uses the inequalities `0≤v_S≤1`, `v_A+v_B≤1+v_(A∩B)`, the required empty and singleton equalities, and `v_S=0` whenever the marked `a` belongs to `S` and `b` does not. The objective is linear in `v`. Each of the four possibilities for the presence of the two marks admits a linear certificate. The Lean source checks the certificates for all 31 labeled positions, including markings with one or both coordinates outside the window. It requires no enumeration of set families or external optimization at verification time.

The official reduction specializes the coefficients and leaves codimension-five cases with exactly two or at least three missing coatoms. It does not settle Phan’s full conjecture.
