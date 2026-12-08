# The values 2 and 10 in A380414

Paolo Xausa’s sequence applies Euler’s totient successively along the increasing prime powers. For every positive index, the value 2 occurs exactly at indices 2 and 3, and the value 10 never occurs. The conjecture that the entire range is contained in {1, 2, 4, 6, 8} remains open. [OEIS A380414](https://oeis.org/A380414)

To prove both assertions, start with the two candidate outputs and invert the six outermost totient operations. If the current candidate set is $S$ and the next prime power is $q$, the next row consists of every even $z\ge0$ with $\varphi(q+z)\in S$.

| Outer levels removed | Prime power just removed | Possible even continuation |
|---:|---:|:---|
| 0 | — | 2, 10 |
| 1 | 2 | 2, 4, 20 |
| 2 | 3 | 0, 2, 22, 30 |
| 3 | 4 | 0, 2, 42, 58 |
| 4 | 5 | 38, 44, 54 |
| 5 | 7 | 62, 74 |
| 6 | 8 | Empty |

The enumeration has a uniform upper bound. If $0<\varphi(m)\le74$, every prime $p\mid m$ has $p-1\mid\varphi(m)$, so $p\le75$. Euler’s product gives

$$m\le\varphi(m)\prod_{p\le75,\ p\text{ prime}}\frac{p}{p-1}<601.$$

Thus testing $q+z\le600$ exhausts each row. After at least one outer level is removed, an actual remaining tail is either zero or the totient of an integer at least 3, so it is even. The empty sixth row rules out both outputs for every $n\ge6$. The five earlier positive indices give $1,2,2,4,4$.

The Lean theorem is `OMA.Xausa.two_and_ten` and the finite inverse bound is `OMA.Xausa.small_totient_inverse_bound`. The Python replay independently computes each totient by counting coprime residues. [Lean source](Xausa.lean) · [Replay](InverseReplay.py)
