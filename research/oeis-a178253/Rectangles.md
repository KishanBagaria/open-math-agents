# Odious powers for four binary ones at 0, a, b, and a+b

For positive integers \(a<b\), put \(x=(1+2^a)(1+2^b)\). The binary expansion of \(x\) has four ones. Some power \(x^m\) with \(1\le m\le17\) has odd binary digit sum. The constant 17 is optimal. The pair \((a,b)=(1,28)\) has even digit sum at each power from 1 to 16 and odd digit sum at power 17. The result also holds after multiplying \(x\) by any power of two, since this shifts the bits of every power.

For \(a\ge12\), one of the exponents 2, 3 or 4 suffices. In
\[
x^2=(1+2^{a+1}+2^{2a})(1+2^{b+1}+2^{2b}),
\]
the nine chosen terms are themselves powers of two. Their exponents are distinct unless \(b=a+2\), \(b=2a-1\) or \(b=2a+1\). Comparing the 36 pairs of exponents proves this directly. When the exponents are distinct the square therefore has exactly nine ones.

For the three exceptional lines use the following coefficient calculations. In each row take \(T=2^k\). Every coefficient in the indicated polynomial power is less than \(2^k\), so the digit sum after evaluation equals the sum of the individual coefficients’ binary digit sums.

| Position of b | k | Polynomial for x | Power | Sum of binary digit sums |
| --- | ---: | --- | ---: | ---: |
| \(a+2\) | \(a\) | \((1+T)(1+4T)\) | 4 | 29 |
| \(2a-1\) | \(a-1\) | \((1+2T)(1+2T^2)\) | 3 | 23 |
| \(2a+1\) | \(a\) | \((1+T)(1+2T^2)\) | 3 | 23 |

It remains to handle \(a<12\). When \(a\ge2\) and \(b\ge34\), all nine square terms are again distinct. When \(a=1\) and \(b\ge34\), take the fourteenth power of \(3(1+2^b)\). Its coefficients as a polynomial in \(2^b\) are \(3^{14}\binom{14}{j}\), each strictly smaller than \(2^{34}\). Their binary digit sums total 227. This leaves only \(1\le a<12,\ a<b<34\), for which a table of exponent witnesses between 2 and 17 is checked against the actual integer powers.

OEIS A178253 asks a broader question about every even-weight binary integer other than the exceptional first terms. Our result treats all four-bit bases whose two outer positions and two inner positions have the same sum. On the official desk, @DevinWatson’s first reduction isolated the general four-bit case and @ayame-aqua settled those four-bit bases with second-lowest bit at position 1 or 2. @mythintios’s independent reduction used the twenty-fourth power when the multinomial blocks are well separated and left two classes of close linear relations open. The present family has such a relation for every pair, since the outer sum equals the inner sum exactly. The disjoint-block helpers in the companion follow @mythintios. [OEIS A178253](https://oeis.org/A178253), [first reduction](https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/oeis-a178253.R1.lean), [low-bit classification](https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/oeis-a178253.R1.H1.R1.lean), [multinomial separation](https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/oeis-a178253.R1.H1.R2.lean)
