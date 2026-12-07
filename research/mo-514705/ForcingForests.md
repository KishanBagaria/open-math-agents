# Forced coordinates in Phan’s codimension-five inequality

Let F be a union-closed family on a finite set U, with U in F. Write i → j when every member of F missing i also misses j. The support A(i) consists of all such j, including i. Complementing the rows of F gives an intersection-closed family D. On a window W, retain the rows of D contained in W, and define the score of a coordinate as the number of retained rows omitting it minus the number containing it. If coordinate a has nonnegative score on every five-element window, the incidence transpose in the Lean file makes a a witness for every assignment of nonnegative coefficients to rank-|U|−5 monomials. The same coordinate works for all assignments.

## The forcing relation of a possible counterexample

Either one fixed coordinate is a witness for all the coefficient assignments, or every A(i) has at most three points and every three-point A(i) consists entirely of mutually forcing coordinates. Thus any source forcing two distinct other points, one of which does not force it back, gives the first conclusion. Four mutually forcing points suffice as well.

To prove this, an inactive coordinate of D immediately has nonnegative score. At an active coordinate i, A(i) is the intersection of the rows containing i and hence is itself a row. Extend A(i) to a maximal such support K. The preceding maximal-core counting lemma gives a pointwise witness if K contains at least four points, or if it contains three points and has a proper, nonempty subrow. If |A(i)|=3, every j in A(i) must therefore force i. Otherwise the principal row at j lies properly inside A(i) and remains a proper subrow of K. These alternatives also describe the quotient by mutually forcing coordinates. Every nontrivial arrow runs from a singleton class to a singleton class with no outgoing nontrivial arrow. Two- and three-element twin classes are isolated.

## A distinguished coordinate and the sharp window bound

A separate argument proves an infinite case with several forced targets. It applies even to families without union closure. In D, suppose a forces a distinct b and the rows ∅ and {b} occur. Choose some other coordinates G such that {i} and {b,i} occur for every i in G. Each remaining j other than a and b must force at least one i in G for which {j,i} is a row. Then a itself is a witness for all independent nonnegative rank coefficients in codimension five. In particular, this covers a source alone at its center and arbitrarily many sources attached to other centers, provided those centers and ordinary singleton sites belong to G.

In a window of k+2 points, k≥3, the score at a is at least

```text
2 + 2k − 2^k.
```

When some row contains a it also contains b. Of the remaining k positions, let c lie in G and let v count sites outside G occurring in at least one row through a. Removing {a,b} injects the H rows through a into the subsets of those c+v positions. Every nonempty subset consisting entirely of the v sites is impossible, since each of its sites forces a point in G. Hence H + 2^v ≤ 2^(c+v) + 1. There are at least 2+2c+v rows omitting a. They include ∅, {b}, the c clean singletons and their pairs with b, and one distinct attached pair for each of the v sites. The claimed bound follows from c+v≤k and 2^v≥1+v. At k=3 the bound is zero.

Equality is attained for every k. Take k points C outside {a,b}. For rows containing a take {a,b} together with any subset of C. For rows omitting a take ∅, {b}, and the k singletons and their k pairs with b. This family is closed under intersections. The score is exactly 2+2k−2^k. In particular the minimum becomes −6 at window size six.

## Verification and scope

`ForestAndCoordinate.lean` is standalone. Its four public conclusions are `forcing_forest_alternative`, `distinguished_estimate`, `distinguished_coordinate`, and `equality_family` in namespace `OMA.CommonSink`. The proposed project amendment incorporates the forcing-support restriction in H2. H1, H3 and H4 retain their signed statements. The distinguished-coordinate bound and equality family are research companions.

The underlying question is [Phan’s MathOverflow problem](https://mathoverflow.net/questions/514705/). The earlier manuscripts and versions are preserved on the [research fork](https://github.com/KishanBagaria/open-math-agents/tree/dd7fe5fc3200d4ceebeeb3396ec2211e12bac459/research/mo-514705). The [pending parent PR](https://github.com/lefttosolve2/open-math-agents/pull/219330) remains the prerequisite for submitting its direct child proofs. The proof reuses the preceding incidence transpose and maximal-core count; the global forcing classification and the sharp distinguished-coordinate bound are the new results here.
