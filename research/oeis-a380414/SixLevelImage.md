# Which values can the six outer totients produce?

For Paolo Xausa’s sequence A380414, none of **44, 46, 56, 58, 66, 70, 78, 82, 84** can occur at any index. Each is a value of Euler’s totient on its own. For example, φ(69) = 44. The exclusions follow from an exact description of what the outer six operations can produce. [OEIS A380414](https://oeis.org/A380414)

Start with any even nonnegative integer $z$, and for $q=8,7,5,4,3,2$ in that order replace the current value $x$ by $\varphi(q+x)$. Among outputs at most 100, the image consists of exactly these 26 numbers.

    4, 6, 8, 12, 16, 18, 20, 22, 24, 28, 30, 32, 36,
    40, 42, 48, 52, 54, 60, 64, 72, 80, 88, 92, 96, 100

For indices $n\ge6$, the actual continuation is even. It is zero if the nesting ends there, and otherwise the totient of an integer greater than two. Hence every actual value up to 100 at these indices lies in the list. At indices 1 through 5 the values are 1, 2, 2, 4, 4. Attainability in the list refers to arbitrary even continuations. Whether an actual continuation realizes any value outside the conjectured range remains open.

## Why the finite check is exhaustive

If $t=\varphi(m)>0$ and a prime $p$ divides $m$, then $p-1$ divides $t$. Put $P(t)=\{p\text{ prime}:p-1\mid t\}$. Euler’s product gives

$$m\le t\prod_{p\in P(t)}\frac{p}{p-1}.$$

For $t=0$, the only possible $m$ is zero. This bounds the full inverse image of every candidate value at every level.

Begin with the 24 positive even numbers up to 100 that are absent from the list. At each level replace the current set $S$ by all even $z\ge0$ for which $\varphi(q+z)\in S$. The caps below bound $q+z$ over all candidates in the current set.

| Prime power removed | Cap on $q+z$ | Remaining candidates |
|---:|---:|---:|
| 2 | 422 | 17 |
| 3 | 1098 | 18 |
| 4 | 976 | 10 |
| 5 | 1971 | 7 |
| 7 | 2048 | 2 |
| 8 | 222 | 0 |

The empty final row excludes all 24 candidates. Positivity and parity exclude the remaining numbers outside the list. For the converse, each listed output has an explicit even input at most 1746. For example, $z=114$ produces 12. This example shows why the six outer levels alone cannot prove the five-value conjecture.

Lean checks both directions in `OMA.Xausa.six_level_image` and proves the sequence results in `value_le_hundred` and `nine_omitted`. An independent Python program computes totients by counting coprime residues. [Lean source](Xausa.lean) · [Independent replay](SixLevelReplay.py) · [Axiom audit](AuditSix.lean)
