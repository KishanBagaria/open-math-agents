# A sharp exponent bound on the two distance-three planes

For positive integers $0<a<b<c$ with $c=a+b+3$ or $c=a+b-3$, let $z=1+2^a+2^b+2^c$. Some positive power $z^m$ with $m\le40$ has an odd number of ones in binary. The bound 40 is sharp over these two planes. At $(a,b,c)=(1011,1712,2726)$, powers 1 through 39 all have even weight and power 40 has odd weight. The result holds for every spacing of the exponents.

## Cover of the integer points

Use the power-22 expansion from [the earlier coefficient proof](https://github.com/KishanBagaria/open-math-agents/blob/66d0a98a5a9b879b00a9c24220de6d6ba9da8424/research/oeis-a178253/SeparatedPowers.md). If all nontrivial differences $|ia-jb|$, for $0\le i,j\le22$, are at least 98, the binary coefficient blocks are disjoint. Their total weight is 8,575. The condition itself implies the needed spacing of all pairs of monomials in the square of side 22, independently of the original problem's stronger separation hypotheses.

Otherwise divide $i,j$ by their gcd. The resulting primitive pair satisfies $ia-jb=d$ with $|d|\le97$. If $i<j$, then $jb-ia\ge b$, so $b\le97$. Direct arithmetic covers the 9,027 admissible signed cases in this box. The maximum first odd-weight exponent there is 21.

For $i\ge j$, the complete nonnegative solution set of the line is $a=A+jn, b=B+in$, $n\ge0$. When $j>0$, choose the least $A\ge0$ such that $iA-d$ is nonnegative and divisible by $j$, and take $B=(iA-d)/j$. When $j=0$, primitivity gives $i=1$, and take $A=d,B=0$. Discard lines inconsistent with $a>0, b>a, c>b$.

## One test for an infinite tail

For a sign $s=\pm3$, put
$$
P(X)=8+2^{3+A}X^j+2^{3+B}X^i+2^{3+A+B+s}X^{i+j}.
$$
Then $P(2^n)=8z$. Write $L$ for the bit length of $P(1)$. Every coefficient of $P^m$ is bounded above by $P(1)^m<2^{mL}$. At every $n\ge mL$, the digits of successive coefficients occupy disjoint blocks. Hence the binary weight of $z^m$ is constant on that tail. The accompanying Lean theorem proves this block argument for arbitrary polynomials over the naturals.

The replay tests one representative at $n=64L$, searching in increasing order for an odd-weight exponent. Over all 58,495 signed primitive lines the largest first witness at this representative was 34. For a line with representative witness $m$, it remains to test only the admissible $n<mL$. The replay checked 28,455,509 such line-parameter cases, counted with overlaps, and the largest first witness was 40. Together with the box and the generic power-22 calculation, these checks cover both entire planes.

## Reproduction and formal scope

Compile VerifyRays.cpp as C++17 with GMP and GMPXX, for example with the command below when those libraries are on the compiler's search path. Each row records $i,j,d,s,A,B,L,m$, followed by the number of admissible prefix cases, their largest first witness, and the number of failures. The last column is zero throughout. The companion checks the complete set of row keys, totals and sharp example.

```sh
c++ -std=c++17 -O3 VerifyRays.cpp -lgmpxx -lgmp -o verify-rays
./verify-rays > rays.txt
python3 CheckRows.py rays.txt
```

Lean verifies polynomial stability, the power-22 generic case and the reduction to a finite bounded statement. The complete numerical enumeration establishing the sharp bound uses exact integer arithmetic in GMP. The conjecture for general four-bit integers remains open. [OEIS A178253](https://oeis.org/A178253)
