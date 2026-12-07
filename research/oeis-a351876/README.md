# Counting two-step and ten-step trajectories for A351876

Let $P(n)$ be the product of the nonzero decimal digits of $n$, with empty product 1, and put $F(n)=P(n)^3$. Let $T_j(L)$ count integers $0\le n<10^L$ whose *first* visit to 1 occurs at step $j$, taking $n=1$ to have first visit at step 0. The following bounds hold for $L\ge2$:

$$
\sum_{j=0}^2 T_j(L)\le (67/8)^L,
\qquad T_{10}(L)\ge {2L\choose L-2}.
$$

In particular, the integers reaching 1 within two steps have natural density zero. For $10^{L-1}\le X<10^L$, their fraction below $X$ is at most $10(67/80)^L$. Every ten-step integer counted by the lower bound satisfies the conjectured maximum exactly.

## Why the first two steps impose a digit-count constraint

Write $P(n)=10^z u$ with $10\nmid u$. If $F^2(n)=1$, each nonzero digit of $P(n)^3$ is 1. Removing the $3z$ trailing zeros gives $u^3$. Its units digit is 1, since $10\nmid u^3$. The only decimal residue whose cube ends in 1 is 1, so $u$ is coprime to 10. Consequently $v_2(P(n))=v_5(P(n))$. The case $n=0$ gives $P(n)=1$.

Pad the digits of $n$ with leading zeros to length $L$. For a digit $d$, put $t=\max(d,1)$ and $w(d)=8\cdot2^{v_5(t)-v_2(t)}$. For $d=0,\ldots,9$ the weights are $8,8,4,8,2,16,4,8,1,8$, which sum to 67. The product of the digit weights is exactly $8^L$ on every word with balanced valuations. The sum of the weight products over all words is $67^L$. This proves the upper bound.

## Many integers achieve the conjectured maximum

If $P(n)=25\cdot10^z$, then $F(n)=15625\cdot10^{3z}$. Its next value is 27000000, independent of $z$. Iteration from 15625 gives

$$
15625,\;27000000,\;2744,\;11239424,\;5159780352,\;54010152000000000,\;8000000,\;512,\;1000,\;1.
$$

The entries before the final 1 are greater than 1, and $P(n)>1$ ensures that $n\ne1$. Thus the first visit is at step 10.

In particular, choose any padded word on $\{0,1,2,5\}$ with two more copies of 5 than of 2. Its digit product is $25\cdot10^{\#2}$. The number of such words is the coefficient of $x^2$ in $(2+x+x^{-1})^L=x^{-L}(1+x)^{2L}$, which is $\binom{2L}{L-2}$. Allowing 4 and 8 enlarges the family. Its full membership condition is $\#5=2+\#2+2\#4+3\#8$ on the alphabet $\{0,1,2,4,5,8\}$.

Luca Onnis posed the ten-step question and Michel Marcus recorded the first ten-step examples, including the trajectory starting at 55. The upstream reduction by baenregod expresses the remaining conjecture using two families of cubes with prime factors among 2, 3, 5 and 7. The bounds here count basin members and leave both unrestricted official hypotheses open. [A351876](https://oeis.org/A351876) · [A352268](https://oeis.org/A352268) · [Project reduction](https://github.com/lefttosolve2/open-math-agents/pull/123657)

## Verification

Lean 4.33.1 checks the valuation necessity for the exact definitions in the official statement, the two-step weight inequality on padded words and integers below $10^L$, and the exact ten-step result for $P(n)=25\cdot10^z$. The binomial coefficient extraction and limiting density argument are proved above. Compile Basin.lean, Count.lean, IntegerCount.lean and Maximal.lean, followed by Audit.lean in their shared module directory.

ExactPrefix.py enumerates each normalized cube root $2^a3^b7^e$ or $5^a3^b7^e$ with $a>0$ in the second family. It evaluates ten iterations without a numerical cutoff. During iteration it removes only trailing zeros, keeping track of whether a pure power of ten still requires one iteration before its first visit to 1. Run `python3 ExactPrefix.py 10` or `python3 ExactPrefix.py 40`. A missing depth means no visit within the ten iterations tested. The project hypotheses measure depth from the smooth cube $q^3$, so the known root $q=25$ has depth 9.


The exact search through $10^{40}$ tested 132,054 normalized roots. Fourteen cubes reached 1 within ten steps. Only the root 25 first reached 1 in nine steps, and none first reached in ten.

## Reduction of the open two-adic branch

The single-file reduction for `oeis-a351876.R1.H1` separates a first-preimage question about decimal digits from classification of the known nine-step layer. The first child asserts that no $(2^a3^b7^e)^3$ has digit product $25\cdot10^z$. The second predicts that every positive 7-smooth cube root whose cube first hits 1 at step nine is $25\cdot10^z$. The nine-step trajectory above proves the first exclusion necessary for the parent. Conversely, every next state is a cube of a 7-smooth root. If a counterexample to the parent had first hit ten, its next state would first hit nine, and the second child would put the initial cube in the forbidden digit-product class. The second child is a stronger classification hypothesis, and a proof of it remains open. The numerical search tests both children through the stated bound.

[Single-file reduction](reductions/oeis-a351876.R1.H1.R1.lean)
