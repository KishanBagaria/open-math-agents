# Three missing coatoms at codimension five

Suppose a finite union-closed family has greatest member `U`, with `|U|=m+5`, and exactly three sets of the form `U\{i}` are absent. For any nonnegative rank-`m` layer coefficients, some coordinate has nonnegative excess in Phan's weighted inequality. The proof below uses an exact rational certificate. It extends the kernel-checked one- and two-missing-coatom results. [Phan's question](https://mathoverflow.net/questions/514705) · [Merged all-coatom case](https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/mo-514705.R1.H2.R1.H2.R1.H2.R2.lean).

Pass to complements relative to `U`. Call the resulting intersection-closed family `D`. The missing singletons are the three sources. For a given source, intersect all members containing it to choose a different point in the intersection. Direct an edge to that point. If no member contains the source, any distinct target works. These choices are fixed across all windows.

After labeling the sources 0, 1, 2, write each graph by the tuple of its three targets. Reordering the sources and labeling previously unseen targets consecutively gives ten possibilities. The verifier finds them by checking each loop-free map from three labeled sources to a universe of six points and taking a canonical representative. For the two shapes `(3,3,3)` and `(3,3,4)`, additionally record whether each of the three pairs consisting of a source and its target is a member of the global complement family. For the remaining eight graph shapes, graph information alone suffices. Thus there are 24 sets of hypotheses.

Each set of hypotheses has a fixed vector of positive integer weights on its marks and one common weight for the other coordinates. The certificate contains these vectors. For a five-point window `C` it suffices to specify which marks lie in it. Label those marks in increasing index order, followed by the other points. Let `v_S` indicate membership of `S⊆C` in the intersection-closed family restricted to `C`. The inequalities used are

* `0≤v_S≤1` and `v_A+v_B≤1+v_(A∩B)`.
* `v_∅=1` and `v_{i}=1` for each singleton in the window other than a source.
* A member containing a source contains its target. If the target is outside the window, no member of the restricted family contains its source.
* When a pair flag is prescribed and both vertices are in the window, the corresponding variable equals that flag.

The score is `∑_S v_S (sum of weights outside S − sum of weights inside S)`. For each case the verifier constructs the allowed inequalities itself. It checks that the claimed nonnegative combination of them equals the score times a positive integer, coefficient by coefficient, including the constant. It checks both 0 and 1 branches wherever the supplied data uses a membership split.

Apply this score inequality to each window `U\B` with `|B|=m` and multiply by its nonnegative coefficient. Transposing the sums as in the one- and two-missing proofs gives a nonnegative weighted sum of coordinate excesses. The weights are strictly positive, so at least one coordinate has nonnegative excess.

Run `python3 ThreeCertificate.py` with `ThreeProofs.json.gz` in the same directory. This uses Python's standard library and integer arithmetic. The optional regeneration mode uses Z3 to find rational multipliers, which the independent verification path checks. The full three-missing-coatom theorem has now been checked in Lean 4.33.1, including graph classification, the local certificates, the passage to arbitrary coefficients and specialization to Phan’s products. The sole axioms reported for OMA.solution are propext, Classical.choice and Quot.sound. [Standalone child proof](proofs/mo-514705.R1.H2.R1.H2.R1.H2.R2.H1.R1.H3.lean) · [Parent reduction](reductions/mo-514705.R1.H2.R1.H2.R1.H2.R2.H1.R1.lean)

The residual case in the updated reduction has at least four missing coatoms and at most six present coatoms forced by another coordinate. A separate product-weight argument settles the seven-target case by pairing windows via exchanges of coordinates. [Product argument and separating family](CodimensionFiveSeparation.lean) · [Independent-coefficient counterexample](FiveIndependent.md)
