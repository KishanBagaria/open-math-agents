# How many predecessors does Recamán’s digit-count map have?

Let `D(x)` count the decimal digits of a positive integer. The map sends `x` to `x / D(x)` when the division is exact, and to `x D(x)` otherwise. Bernardo Recamán Santos asks whether every orbit is eventually periodic. The inverse map already has a precise description. [Original question](https://mathoverflow.net/questions/412623)

**Every positive target has one, two, or three positive predecessors. All three occur together for arbitrarily large targets.** Every target at least 5 can also be reached by an arbitrarily long run of exact divisions, with a starting value at least twice as large for each additional step. [Lean proof](Inverse.lean)

## Which integers map to a target?

Given a positive integer `y`, find the first positive `d` with `yd < 10ᵈ`. Such a digit length exists by exponential growth. At this length `yd` has exactly `d` digits. For `d > 1`, minimality gives `10^(d−1) ≤ y(d−1) ≤ yd`. The case `d = 1` follows from `y ≥ 1`. Thus `yd` is a division predecessor.

There is a second division predecessor precisely when `y(d+1) ≥ 10ᵈ`, and it equals `y(d+1)`. Indeed `y(d+1) < 10^(d+1)`. For every `e ≥ d+2`, the bound `ye < 10^(e−1)` follows by induction since the right side grows tenfold. Smaller lengths fail by minimality. A multiplication predecessor must solve `x D(x) = y` with `D(x) ∤ x`. The function `x ↦ x D(x)` is strictly increasing, giving at most one additional predecessor.

For `5 ≤ y ≤ 9`, take the strict division predecessor `2y`. For `y ≥ 10` the first digit length above is already at least 2. Iterating this backward construction proves the assertion about arbitrary runs. For each of 1, 2, 3 and 4, the only positive integer that can ever reach it is the target itself. Thus a positive target has an infinite backward orbit exactly when it is at least 5. In particular every periodic orbit containing a value at least 5 has an infinite basin. [Lean proof of the classification](Basins.lean)

## An unbounded family where all three predecessors occur

For an integer `r ≥ 1` put `d = 10^r`, `k = d−2r+1`, `E = 10^(k−1)`, and `A = dE`. Then `dA = 10^d`. Set

```
q = floor(A/k²)
x = kq−1
y = kx
```

The floor bounds give `0 < A−y ≤ k²+k`. Here `6 ≤ k < d ≤ 2k` and `E ≥ 4(k+1)²`. These inequalities imply `E ≤ x < 10E` and `d(k²+k) ≤ y`. Thus `x` has exactly `k` digits and is congruent to −1 modulo `k`. It maps to `y` by multiplication. Also `dy < 10^d ≤ (d+1)y`, so both `dy` and `(d+1)y` are division predecessors. All three are distinct, and `y ≥ d`. The first construction gives `y = 999999990`, reached from `111111110`, `9999999900`, and `10999999890`. [Lean theorem three_predecessors_unbounded](Inverse.lean)

## Frequency of targets with more than one predecessor

The following asymptotic argument is a mathematical proof on paper. The Lean file verifies its exact division-window criterion and the bound of three. Write `B(X)` for the number of positive integers up to `X` with at least two predecessors. Then, with decimal logarithms,

```
liminf B(X) log₁₀(X) / X = 10/9
limsup B(X) log₁₀(X) / X = 19/9.
```

In particular, the set of targets with a unique predecessor has natural density one.

**Counting the second division parent.** Define `a_j = floor((10^j−1)/(j+1))` and `b_j = floor((10^j−1)/j)`. Two division parents occur exactly on the disjoint integer intervals `(a_j, b_j]`. This follows from the inequality `jy < 10^j ≤ (j+1)y`. The intervals are ordered since `a_(j+1) > b_j`. The width `w_j = b_j−a_j` equals `10^j/(j(j+1)) + O(1)`. Their partial sum `S_j` satisfies `S_j ∼ (10/9)10^j/j²`. For instance `w_(j−1)/w_j → 1/10`, so summing the geometric ratios gives `S_j/w_j → 10/9`.

Let `U(X)` count these double-division targets. At `X=b_j` the normalized count `U(X) log₁₀(X)/X` tends to `10/9`. At `X=a_(j+1)` it tends to `1/9`. On the gap between these endpoints the numerator count is constant and `log₁₀(X)/X` is decreasing for large `X`. Within each interval the count lies between its endpoint counts and the normalizing factors at its ends have ratio tending to one. These two limits are therefore the global limsup and liminf.

**Counting multiplication parents.** Let `t` be the last positive integer with `t D(t) ≤ X`. From `t D(t) ≤ X < (t+1)D(t+1)` and `D(t) ∼ log₁₀(t)` it follows that `t ∼ X/log₁₀(X)`. Among the first `t` integers, the fraction divisible by their digit count tends to zero. For any fixed `J`, discard the first `10^J` integers. In each remaining digit band the proportion of multiples of the digit count contributes at most the length of the band divided by `J`, plus one. There are `O(log t)` bands. Taking `t → ∞` and then `J → ∞` proves the claim. Strict increase of the product implies that the number of targets with a multiplication parent is asymptotic to `X/log₁₀(X)`.

**Correcting for targets counted twice.** In the `j`th overlap window, every multiplication parent has at least `j/2` digits for large `j`. Indeed, fewer digits would give `x D(x) ≤ 10^(j/2) j`, below the start of the window. Successive multiplication images within this interval differ by at least `j/2`. Thus there are at most `1+2w_j/j` such targets, even counting all product images. Summing through interval `j` gives `O(10^j/j³)` by the same geometric-ratio estimate. For every `a_j < X ≤ a_(j+1)` this is `O(X/(log X)²)`, which vanishes on the scale of the two limits. Inclusion-exclusion now gives the claimed constants.
