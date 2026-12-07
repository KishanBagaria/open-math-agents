# How many central trinomial coefficients have 3-adic valuation one or two?

Let $T_n=[X^n](1+X+X^2)^n$. For every $d\ge3$, the exact numbers of indices $0\le n<3^d$ with valuations one and two are respectively
$$
N_1(d)=(d+2)2^{d-2},\qquad
N_2(d)=(d^2+9d-12)2^{d-5}.
$$
The second expression takes integer values also at $d=3,4$, giving 6 and 20. All $N_1(d)$ coefficients are excluded as perfect powers. Among the $N_2(d)$ coefficients only squares could be perfect powers; the unit and binary checks in the [main reduction](Trinomial.md) impose further restrictions. Independently, the companion [ray theorem](NonpowerRays.lean) proves that neither $T_{45\cdot3^j}$ nor $T_{72\cdot3^j}$ is a perfect power for any $j\ge0$. Both coefficients are 18 modulo 27.

## From the Catalan congruence to carry counts

For $n>0$, set $D_n=(n+1)\binom{2n-2}{n-1}/n$. The proved modulo-27 congruence makes $D_n$ and $T_n$ have the same 3-adic valuation whenever either has valuation below three. Write $A(u)=v_3\binom{2u}{u}$. By Kummer's theorem $A(u)$ is the number of carries in doubling $u$ in base three. The number of outgoing carries includes a carry from the highest occupied digit.

For $n=3u+1$, doubling $n-1$ just shifts the digits of $u$ and $n,n+1$ are units. Thus $v_3(D_n)=A(u)$. For $n=3u$ with $u>0$, the identity $\binom{2n-2}{n-1}=n\binom{2n}{n}/(2(2n-1))$ cancels the denominator of $D_n$; again the valuation is $A(u)$. The exceptional index zero has $T_0=1$ and contributes to neither count. For $n=3u+2$ the last digit of $n-1$ is one, which produces no outgoing carry. Therefore $v_3(D_n)=1+A(u)+v_3(u+1)$.

Take $h=d-1$ and let $C_j(h)$ count the $h$-digit words with $j$ carries, allowing leading zeros. In the last residue class, valuation one means that every digit of $u$ is zero or one, giving $2^h$ choices. For valuation two, $A(u)=1$ and the least significant digit must be zero or one. Indeed any word with no carries uses only zeroes and ones and already has $v_3(u+1)=0$. Each of the two permitted least digits contributes no carry, leaving $2C_1(h-1)$ choices. Hence
$$
N_1(d)=2C_1(h)+2^h,\qquad N_2(d)=2C_2(h)+2C_1(h-1).
$$

## Counting words

While processing a word from least to most significant digit, split each $C_j$ by final carry into $Z_j$ and $O_j$. For a digit with incoming carry zero there are two ways to produce zero and one way to produce one. With incoming carry one these multiplicities are reversed. Appending a digit therefore gives
$$
Z'_j=2Z_j+O_j,\qquad O'_j=Z_{j-1}+2O_{j-1},
$$
with $Z_0=1$ initially and all other entries zero. In particular $C_1(h)=(h+1)2^{h-2}$ for $h\ge1$, and $C_2(h)=(h^2+7h-2)2^{h-5}$ for $h\ge2$. Substitution gives the claimed formulas.

[TernaryCounts.lean](TernaryCounts.lean) checks the six recurrence entries simultaneously by induction and proves both closed forms for the branches above. Its formulas use rational arithmetic to cover small values of $h$. The identification of the recurrence with ternary words and with the trinomial valuations is the argument above. The [digit sieve](TernarySieve.md) provides a separate evaluation for individual indices.
