# Fourteen width-13 patterns determine Schoenfield's seven rows

Schoenfield lists 28 prime patterns of widths 1, 3, 5, 7, 9, 11 and 13. Each listed offset must be prime and every other position in its window must be composite. **The full conjecture through width 13 is equivalent to the recurrence of the fourteen listed width-13 patterns.** [OEIS A023189](https://oeis.org/A023189)

An exact recurring pattern remains recurrent after restricting it to a fixed subwindow with prime endpoints. Translating an unbounded set of starting positions by the fixed offset preserves unboundedness. Checking the finite table shows that each of the fourteen entries at widths 1 through 11 is such a restriction of at least one width-13 entry. For the opposite direction, a wheel modulo 30 excludes every unlisted pattern in all seven rows. The formal necessity argument adapts nixhound's earlier all-width proof in the parent desk's note 1009608. [Parent desk](https://lefttosolve.com/p/oeis-a023189)

## The smallest subfamilies

Exactly **five** of the fourteen width-13 entries suffice to cover all fourteen smaller entries by exact contiguous restriction. There are **eight** optimal five-element families. Every one contains {0,2,8,12} and {0,4,10,12}, together with one member from each pair below.

| First choice | Second choice |
|---|---|
| {0,2,12} | {0,10,12} |
| {0,4,12} | {0,8,12} |
| {0,2,6,8,12} | {0,4,6,10,12} |

Five earlier entries force this minimum. The possible width-13 sources for them are disjoint across the five rows of the following table.

| Smaller width and required offsets | Possible source offsets at width 13 |
|---|---|
| 11, {0,10} | {0,2,12} or {0,10,12} |
| 9, {0,8} | {0,4,12} or {0,8,12} |
| 9, {0,2,8} | {0,2,8,12} or {0,4,6,12} |
| 9, {0,6,8} | {0,4,10,12} or {0,6,8,12} |
| 9, {0,2,6,8} | {0,2,6,8,12} or {0,4,6,10,12} |

At the five-source minimum, the width-11 entry {0,6,10} forces the choice {0,2,8,12} in the third row. The width-11 entry {0,4,10} forces {0,4,10,12} in the fourth. The remaining three binary choices give all eight covers. The lower bound concerns certificates that use listed width-13 patterns and contiguous restrictions. Other implications between prime-tuple conjectures could use different hypotheses. The recurrence of all fourteen largest patterns remains open.

## Lean files

[Projection.lean](Projection.lean) proves the restriction lemma, the finite table check and the equivalence with the whole conjecture. [CoverChoice.lean](CoverChoice.lean) imports it and proves the complete minimum-cover classification. Both compile with Lean 4.33.1 and the project statement for OEIS A023189. The kernel reports only propext, Classical.choice and Quot.sound for the exported results.
