# The three non-square residue classes modulo seven

Let `m(n)` be the least absolute value of a coordinate in an integral representation of `n` as a sum of three squares. Set `m(n)=0` when no such representation exists.

**Theorem.** If `n ≡ 3, 5, or 6 (mod 7)`, then `6m(n)² > n` if and only if `n=3·4ʲ` for a nonnegative integer `j`.

Assume `6m²>n`, where `m=m(n)`. In any representation by nonnegative coordinates all three coordinates are in `[m,2m)`. Every coordinate of every integral representation has absolute value at least `m`.

**The residue calculation.** For each triple `(a,b,c)` over the field with seven elements whose squared norm is 3, 5 or 6, either the three entries coincide or some permutation `(x,y,z)` satisfies `6x−3y−2z=0`. The finite lemma checks all 343 residues. When the second alternative holds for the integer coordinates, the following transformation has three integral coordinates and preserves the norm.

```
(6x−3y−2z, −2x−6y+3z, 3x+2y+6z) / 7
```

Modulo seven the last two numerators are respectively two and four times the first. The matrix rows are orthogonal and have squared length 49. The first numerator is strictly between `−4m` and `7m`, contradicting minimality. Every nonnegative representation therefore has three equal residues modulo seven.

**Congruence to every power of seven.** Write `T` for the orthogonal transformation with cyclic rows `(6,3,−2)/7`, `(−2,6,3)/7`, `(3,−2,6)/7`. For any nonnegative representation `v`, both `Tv` and `T⁻¹v` are integral because the coordinates of `v` agree modulo seven. Their entries are positive since the least possible numerator exceeds `6m+3m−4m`.

We show by induction that `7ʲ` divides every coordinate difference of every such representation. Suppose this holds for `j`. Since `7(T+T⁻¹) = 11I+J`, with `J` the all-ones matrix, eleven times each difference in `v` is seven times the sum of the corresponding differences in `Tv` and `T⁻¹v`. It follows that `7^(j+1)` divides each difference in `v`. Every nonnegative representation is consequently diagonal. In particular `n=3m²`.

**Excluding an odd factor in the primitive case.** Suppose `4∤n` and `n>3`. The preceding conclusion makes `m` odd and greater than one. Take an odd prime `p∣m`. Lagrange’s four-square theorem gives `p=w²+x²+y²+z²`, ordered so `w,x>0`. A quaternion of norm `p` gives an integer matrix with orthogonal rows of squared length `p²`. One entry is `B=2(wx+yz)`, strictly between zero and `p` because `p−B=(w−x)²+(y−z)²` and `p` is odd. Applied to two cube vertices differing in the corresponding input sign, that output entry changes by `2B`. Thus at least one of the two integral outputs has a coordinate outside `{−p,p}`. Its squared norm is `3p²`. Scaling by `m/p` and taking componentwise absolute values gives a nonnegative n-representation that is not diagonal, a contradiction.

The case of a factor four follows from `m(4n)=2m(n)`: if three squares sum to a multiple of four, all three coordinates are even. Division by four preserves non-square residue status modulo seven. At the primitive exceptional value three, `m(3)=1`. This proves the asserted classification. The dyadic identity and the values on `3·4ʲ` were already formalized in @Air-crypto’s parent reduction. [Parent reduction](https://github.com/lefttosolve2/open-math-agents/pull/175414#reductions/oeis-a375204.R2.lean)

Together with the modulo-three, modulo-five and power-of-nine results, the covered inputs on which the inequality holds have natural density `3/4+(1/4)(3/7)=6/7`. The omitted exceptional powers have density zero. This density is for the classes established by these arguments. [Original least-coordinate question](https://math.stackexchange.com/questions/4985056/large-smallest-square-in-a-sum-of-three-squares) · [OEIS A375204](https://oeis.org/A375204)

The residue check, rotation, divisibility induction and primitive-case theorem are in the official reduction. `Exceptions.lean` verifies the exact classification.
