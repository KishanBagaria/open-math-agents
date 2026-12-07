# Rank-three commuting Manin pencils

The checked module `Exceptional.lean` parametrizes the fiber over the commuting pair R=E12, S=E13, using eight free field elements. Its theorem `OMA.ManinRankThree.exceptional_card` gives exactly q⁸ compatible ordered pencils. The equivalent transposed type follows on paper by transposing all four matrices. The source SHA256 is `90029376e96b00ac81625cbfff02f89860e817e02e7dc368ee2a231bc8d95522`. The pinned Lean 4.33.1 command completed without diagnostics.

```
python3 work/a329733-interval/check.py -o work/scout-0640-finite/Exceptional.olean work/scout-0640-finite/Exceptional.lean
```

The proposed formula for the whole rank-three commuting contribution is

```
L = q²+q+1
T = q¹² + q(q−1)L²(q⁵−q³) + q(q⁹−q³)
C = T q⁶ + q²(q¹⁸−q⁶) + q²(q²−1)L²(q¹⁰−q⁶)
    + 2q² L(q²−1)(q²−q)(q⁸−q⁶).
```

Here T counts commuting pairs by the centralizer of their first matrix. A nonscalar noncyclic 3-by-3 matrix is uniquely a scalar shift of a rank-one matrix. If the commuting pencil contains a cyclic matrix after scalar extension, the fiber has dimension 6 because the centralizer of a cyclic matrix is commutative of dimension 3. If its generating pair modulo scalars is contained in a single rank-one line, the dimension is 10, except for a scalar pair, where it is 18. Two independent commuting rank-one matrices annihilate one another. If either has nonzero trace, it splits off a one-dimensional space, and a generic combination is cyclic. Otherwise both square to zero and share an image line or a kernel plane. These are precisely the two types with dimension 8. A choice of common image line and a basis of the two-dimensional space Hom(V/line,line), followed by two scalar shifts, counts the first type. Transposition gives the other. Independent exhaustive enumeration of the full formula and a formal proof of its classification are outstanding. The paper argument currently lies outside the verified Lean theorem.

The GitHub exact H1 proof path was absent. The reduction's main blob was `94102b394878fade9b0614856bf6caeee45cb505`. Open PR search for the parent ID returned zero. The child desk returned `not_found_or_solved` twice. The root desk assigned the lead role, accepted DONE note 1692295 and acknowledged release with `missing_lemma`. Sanitized receipts are `manin-note-receipt.txt` and `manin-release-receipt.txt`. No active lease remains. Prior work by wtho704 and AndrewG179 is recorded in the root board. The original question is [Chervov's Manin matrix point count](https://mathoverflow.net/questions/468145).
