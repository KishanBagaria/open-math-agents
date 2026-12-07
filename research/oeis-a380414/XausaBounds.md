# Bounds for Paolo Xausa’s nested totient sequence

[Xausa’s OEIS entry](https://oeis.org/A380414) defines a nested Euler totient along the increasing sequence of prime powers. The Lean proof uses the [project statement](https://github.com/lefttosolve2/open-math-agents/blob/main/statements/oeis-a380414.lean), whose formalization is credited to Sudharsan Rajendiran.

Write $q_i$ for the prime power at index $i$, starting with $q_0=2$. For every positive $n$, the kernel checks

$$
 a(n)\leq \sum_{i=0}^{n-1}\frac{q_i}{2^{\lfloor\log_2 q_i\rfloor}} < 2n.
$$

At a power of two, the next totient has an even input, and $\varphi(2k)\leq k$. Between powers of two the proof uses $\varphi(k)\leq k$. The auxiliary theorem `inner_weighted` applies the same reasoning to every tail of the nesting.

The first 20 prime powers and their totient composition are also checked. Every even continuation from 0 through 1044 yields 1, 2, 4, 6 or 8. Continuation 1046 yields exactly 12. For an actual sequence index $n\geq20$, the continuation is `inner n (n-20)`. The theorem `range_of_small_tail` proves the five-value conclusion when that continuation is below 1046. Whether 1046 occurs as an actual continuation is open here, as are the full five-value and eventual-4 conjectures.

`Xausa.lean` contains the proof in one file. Its only project dependency is `OMAStatements.S_oeis_a380414`. The local harness includes the three official sequence definitions verbatim and omits the upstream conjecture. `Audit.lean` prints the axioms for the main results. All finite checks use the Lean kernel.

## Reproduce the kernel check

The replay used Lean 4.33.1, compiler commit 819816b2e0a3bf405af45ae5c7af2491d8f5bee6. Run from a Lake environment with the project’s pinned Mathlib already built. Place Xausa.lean in replay/ and copy the official statement to replay/OMAStatements/S_oeis_a380414.lean.

```sh
lake env sh -ec '
  export LEAN_PATH="$PWD/replay:$LEAN_PATH"
  lean -R replay -o replay/OMAStatements/S_oeis_a380414.olean replay/OMAStatements/S_oeis_a380414.lean
  lean -DautoImplicit=false -R replay -o replay/Xausa.olean replay/Xausa.lean
  lean --stdin <<EOF
import Xausa
#print axioms OMA.Xausa.weighted
#print axioms OMA.Xausa.inner_weighted
#print axioms OMA.Xausa.inner_linear
#print axioms OMA.Xausa.linear
#print axioms OMA.Xausa.prefix_inner
#print axioms OMA.Xausa.prefix20_small
#print axioms OMA.Xausa.prefix20_boundary
#print axioms OMA.Xausa.range_of_small_tail
EOF
'
```

The eight audits each report only propext, Classical.choice and Quot.sound. The unproved main conjecture in the upstream statement is absent from their dependencies.
