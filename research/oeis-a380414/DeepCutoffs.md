# Four sharp cutoffs in A380414

The values **138, 140, 148 and 216 never occur** in Paolo Xausa’s nested totient sequence. Each is possible with six outer operations. The table gives the first depth that rules it out, together with an even input that still works one level earlier. [OEIS A380414](https://oeis.org/A380414)

| Output | First impossible depth | Last possible depth | Even input at that depth |
|---:|---:|---:|---:|
| 138 | 11 | 10 | 8,142 |
| 140 | 10 | 9 | 12,634 |
| 148 | 11 | 10 | 4,726 |
| 216 | 9 | 8 | 5,882 |

At depth $k$ the input is an arbitrary even nonnegative integer $z$. Starting with $z$, apply $x\mapsto\varphi(q_i+x)$ for the first $k$ prime powers in reverse order. Each additional inner operation with $q_i>2$ produces an even continuation for the shallower composition. Therefore the possible outputs form nested sets as depth increases, starting at depth one. A witness at the last possible depth and an empty inverse image at the next depth prove each cutoff for every positive depth. For the actual sequence, shorter indices are covered by the earlier bound $a(n)<2n$. From the cutoff onward, the actual continuation is even.

## Inverting a totient exactly

For $t>0$, every prime $p$ dividing an input $m$ with $\varphi(m)=t$ has $p-1\mid t$. The algorithm lists these possible primes from the divisor pairs of $t$. It chooses a subset for the prime support, dividing the remaining target by $p-1$ whenever it includes $p$. If the remaining target at the end is $b$, the corresponding candidate is $b$ times the product of the chosen primes. Euler’s product formula ensures that the true prime support generates $m$. Checking each candidate’s totient removes extraneous inputs. At $t=0$ the unique preimage is zero. The Lean theorem proves that list membership is equivalent to $\varphi(m)=t$ for every pair of natural numbers. [Verified inverse algorithm](FastInverse.lean)

Starting from a desired output, the next backward step replaces each current value $v$ by all even differences $m-q_i$ with $m\ge q_i$ and $\varphi(m)=v$. The Lean kernel evaluates the empty final rows and verifies each witness in the table. The independent Python replay uses a sieve and bounds all possible inputs at each step using Euler’s product. [Cutoff proof](ExactDepths.lean) · [Independent replay](DeepReplay.py)

## What happens below 101

The 26 values through 100 attainable at depth six are all still attainable at depth twenty. Explicit even inputs verify this at depth twenty. Nesting then proves the same exact image at every intervening depth. These witnesses describe arbitrary continuations. Determining which continuations the actual sequence supplies remains part of the five-value conjecture. [Depth-six classification](SixLevelImage.md) · [Stability proof and witnesses](Stability.lean)
