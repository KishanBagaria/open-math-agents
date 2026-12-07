# Kernel-checked irreducibility at six Boole periods

Let $f(x)=x-1/x$. Take $N_0=X$, $D_0=1$, $N_{j+1}=N_j^2-D_j^2$, $D_{j+1}=N_jD_j$, and $g_j=N_j-XD_j$. The Lean kernel checks that $g_p$ is irreducible over the rationals for each of

$$p=5,\ 17,\ 23,\ 101,\ 167,\ 191.$$

These are explicit unconditional theorems about the rational polynomials. The largest has degree $2^{191}-2$. None of the proofs expands a period polynomial. [Original question](https://mathoverflow.net/questions/503833) · [Precision-nine mathematical argument](https://github.com/KishanBagaria/open-math-agents/blob/cf1cada8c70e4756c0137f73f3679f8bad774595/research/mo-503833/PrecisionNine.md)

## Proof and arithmetic certificates

The general theorem in `BooleCriterion.lean` takes a prime $p>3$ for which $W=(2^p+1)/3$ is prime and $-3$ has order $W-1$ modulo $W$. In characteristic three, the residue polynomial is the cube of an irreducible polynomial, up to a unit. In the cyclotomic ring $(\mathbb Z/9)[z]/(\Phi_W)$, a projective return calculation gives a nonzero defect. The proof transfers this computation to an integral evaluation of $g_p$ and excludes the square of the residue ideal. Gauss's lemma then yields irreducibility over $\mathbb Q$.

The defect calculation and ideal-square exclusion work for every prime Wagstaff quotient $W>3$, independently of the order of $-3$. The order assumption enters when identifying one irreducible residue factor.

`BoolePrimeCases.lean` verifies 68 recursive Lucas primality and order certificates. Each uses the full prime factorization of the predecessor, a modular-power equality, and one modular nonidentity for each distinct prime factor. A proved binary modular exponentiation algorithm carries out all computations in the kernel. The declarations `OMA.BoolePrimeCases.irreducible_101`, `irreducible_167` and `irreducible_191` are the three large cases. The other three declarations use the same naming convention.

The two principal source files require Mathlib and Lean 4.33.1. Build `BooleCriterion.lean` first and place its compiled module on the Lean path for `BoolePrimeCases.lean`. The general and specialized proofs use only the foundational axioms `propext`, `Classical.choice`, and `Quot.sound`. The case checks and their conclusion over $\mathbb Q$ are formalized. The stronger irreducibility conclusion over $\mathbb Q_3$ is proved in the linked manuscript.

The original project statement is credited to @max-otc and the earlier use of the characteristic-three Cayley conjugacy to @zhoubobby. The published precision-nine argument supplied the lifting step for the three large cases. [Project desk](https://lefttosolve.com/api/desk/board?problem=mo-503833)
