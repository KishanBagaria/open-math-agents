# Two missing coatoms at codimension five

Let a finite union-closed family have greatest member `U`, with `|U|=m+5`. If exactly two sets of the form `U\{i}` are absent, the weighted coordinate inequality holds for every choice of nonnegative coefficients on the rank-`m` subsets. This extends the all-coatom theorem of JJYYY-JJY and the preceding one-missing-coatom result. [Phan's question](https://mathoverflow.net/questions/514705) · [All-coatom theorem](https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/mo-514705.R1.H2.R1.H2.R1.H2.R2.lean).

For each missing coatom, say indexed by `a`, choose a partner `b≠a` such that every family member omitting `a` also omits `b`. To find one when some member omits `a`, take the union of all such members. This union is a proper subset of `U\{a}`. Choose any missing element other than `a`. If every member contains `a`, choose any other element of `U`.

The two resulting directed edges have one of four shapes. The following coordinate weights work simultaneously in every rank-`m` fiber.

| Edges | Marked weights in the order shown | Other coordinates |
|---|---|---|
| `a→c, c→a` | `a,c` have weights `1,1` | 2 |
| `a→c, c→b` | `a,c,b` have weights `3,2,2` | 3 |
| `a→b, c→b` | `a,c,b` have weights `4,4,2` | 3 |
| `a→b, c→d` | `a,c,b,d` have weights `7,7,5,5` | 6 |

Complement the extensions of a fixed rank-`m` set in `U`. This produces an intersection-closed family on five elements containing the empty set and every singleton other than the two exceptional sources. If a complement contains a source, it contains its target. When the target lies outside the five-element window, the source cannot occur.

Order the marked vertices that occur in the window by their fixed global index. This gives 4, 8, 8 and 16 distinct cases according to which marked vertices occur. Write `v_S` for membership of each subset. Each linear certificate proves nonnegativity of

```
∑_S v_S (sum of the weights outside S − sum of the weights inside S)
```

using only `0≤v_S≤1`, `v_A+v_B≤1+v_(A∩B)`, and the membership values forced by the marks and singletons. Summing with the nonnegative layer coefficients gives a nonnegative weighted sum of the coordinate excesses, so some coordinate's excess is nonnegative. All four weight systems and every stated case are proved in Lean.

The actual Phan conjecture uses the products of nonnegative coordinate variables as its rank-`m` coefficients. The direct proof of the exactly-two child is queued locally until its parent is merged.
