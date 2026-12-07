# A decimal 5 after adding one digit to the exponent

For every integer exponent of the form $e=r+a10^j$ with $0\le r\le91$, $1\le a\le9$, $j\ge0$, and $e>91$, the decimal expansion of $3^e$ contains a 5. This proves the first hypothesis of the project's second reduction of Shyam Sunder Gupta's A131617 conjecture. The other hypothesis concerns propagation from remainders greater than 91. [Sequence](https://oeis.org/A131617) · [Parent reduction](https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/oeis-a131617.R2.lean)

For $j<90$ there are 73,359 admissible parameter triples. Repeatedly raising to the tenth power modulo $10^{160}$ computes the residue of $3^{10^j}$. From that residue one obtains the last 160 digits of $3^e$. The Lean certificate supplies a position for each case, and the kernel checks that the indicated digit is 5. Position zero is the units digit. The largest first-five position is 154, attained at $j=89$, $a=4$, $r=3$.

For $j\ge90$, write $U$ for the least residue modulo $10^{85}$ of $(3^{10^{90}}-1)/10^{90}$. Modular exponentiation checks the initial congruence. Raising to the tenth power and bounding the quadratic binomial remainder proves by induction that $3^{10^j}$ has the form $1+10^j(U+10^{85}k)$ for a natural number $k$. Since $3^r<10^j$, the 85-digit block of $3^e$ starting at position $j$ is the least residue of $a3^r U$ modulo $10^{85}$, padded with zeros when necessary. All 828 choices of $(a,r)$ give a 5 in this block. Independent exact arithmetic puts the latest first 5 at offset 65.

The full proof checks both finite tables and the induction in Lean. [Single-file Lean proof](proofs/oeis-a131617.R2.H1.lean) · [Independent numerical replay](VerifyDigits.py)
