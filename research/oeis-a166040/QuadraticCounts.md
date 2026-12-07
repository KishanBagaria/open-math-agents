# Counting zero Jacobi sums at moduli \(Dp^2\)

For an odd modulus \(N=2n+1\), let \(\chi_N(r)=(r/N)\) be the Jacobi symbol and write \(S_N(u)=\sum_{r=1}^u\chi_N(r)\), with \(S_N(0)=0\). The sequence \(a(n)\) counts the indices \(1\le u<N\) at which \(S_N(u)=0\). Including the empty prefix gives \(a(n)+1\). [OEIS A166040](https://oeis.org/A166040)

## A quadratic formula for each residue class

Fix a positive odd nonsquare \(D\). Compute the \(D\) integers \(S_D(0),\dots,S_D(D-1)\) once. For each residue \(0\le t<D\), put \(c=\chi_D(t)\), and define

$$
A_D(c)=\sum_{j=0}^{D-1}\sum_{i=0}^{D-1}
 [S_D(i)=cS_D(j)],\qquad
B_D(t,c)=\sum_{j=0}^{D-1}\sum_{i=0}^{t-1}
 [S_D((tj+i)\bmod D)=cS_D(j)].
$$

For every odd prime \(p=Dk+t\),

$$
a\!\left(\frac{Dp^2-1}{2}\right)+1
   =p\bigl(kA_D(c)+B_D(t,c)\bigr).
$$

Thus on each fixed residue class the answer plus one is exactly the quadratic polynomial
\[
\frac{A_D(c)}D\,p^2+
\left(B_D(t,c)-\frac{tA_D(c)}D\right)p.
\]
The identity includes primes dividing \(D\), for which \(c=0\). The Lean theorem is \(\texttt{OMA.JacobiQuadratic.quadratic_counts}\). It uses the original sequence definition and imports only that statement and Mathlib. [Lean proof](QuadraticCounts.lean)

## Proof

Because \(D\) is nonsquare, some prime in its factorization occurs to odd multiplicity. Choose a quadratic nonresidue modulo that prime and the residue 1 at every other prime divisor. The Chinese remainder theorem gives a unit whose Jacobi symbol is \(-1\). Multiplying all residues by this unit permutes them and reverses their character sum, so a complete period sums to zero. It follows that \(S_D(u)\) depends only on \(u\bmod D\).

The factor \((r/p)^2\) removes exactly the multiples of \(p\) from the sum for \(D\). Multiplicativity gives
\[
S_{Dp^2}(u)=S_D(u)-cS_D(\lfloor u/p\rfloor).
\]
The right side has period \(Dp\). Inside its first period write \(u=jp+i\) with \(0\le j<D\) and \(0\le i<p\). The zero condition becomes
\[
S_D((tj+i)\bmod D)=cS_D(j).
\]
For fixed \(j\), each complete block of \(D\) consecutive values of \(i\) traverses all residues once. There are \(k\) complete blocks and a terminal block of \(t\) values. Summing over \(j\) yields \(kA_D(c)+B_D(t,c)\) zeros in one period. The full range \(0\le u<Dp^2\) contains \(p\) such periods.

## Examples and a consequence

At \(D=3\) the heights are \(0,1,0\). The pairs \((A,B)\) for \(t=1,2\) are \((5,3)\) and \((4,2)\), respectively. For instance \(p=7\) gives \(a(73)=7(2\cdot5+3)-1=90\). At \(D=5\) the heights are \(0,1,0,-1,0\). The four nonzero residue classes give \((11,5),(11,6),(11,7),(11,8)\). These computations recover and extend the base-three families in the related reduction. [Signed reduction](https://github.com/lefttosolve2/open-math-agents/pull/219330/commits/e9afaea6603d6cc38b1c8824c236ede1e9fcc9aa)

The leading coefficient has a direct interpretation. If \(L_h\) is the number of indices \(i<D\) with height \(h\), then \(A_D(c)=\sum_h L_hL_{ch}\). In particular
\[
2(A_D(1)-A_D(-1))=\sum_h(L_h-L_{-h})^2.
\]
When \(D\equiv1\bmod4\), the character is even. Pairing the final \(i\) terms of the complete period with the initial \(i\) terms gives \(S_D(D-1-i)=-S_D(i)\). Thus \(A_D(1)=A_D(-1)\), and the normalized counts \(a((Dp^2-1)/2)/p^2\) approach the same limit \(A_D(1)/D\) along all primes. This histogram consequence follows from the displayed identity. The Lean file proves the exact counting formula.

An independent Python calculation matched all 1,073 in-range pairs with odd nonsquare \(D\le100\) and odd prime \(p<100\) in the published table through index 400,000. Download the table and run the script with its path as the sole argument. The Lean proof was checked with version 4.33.1. Its axiom report lists only propositional extensionality, classical choice, and quotient soundness. [Table](https://oeis.org/A166040/b166040.txt), [verification script](check_quadratic.py)
