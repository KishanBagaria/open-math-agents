# Local obstructions for Bogdanov’s integer recurrence

For $a>0$ and $d$ integers, set $x_1=a$ and form the rational sequence
$$
x_{n+1}=x_n+\frac{x_n(x_n+d)}{n}.
$$
The original question asks whether any pair produces an everywhere positive, strictly increasing sequence of integers. Existence is open. Will Sawin suggested studying the dynamics over the $p$-adic integers in a comment on the original question. Ordinarybob's Left to Solve reduction separates odd and dyadic divisibility. Parton69 subsequently proved dyadic divisibility after reaching an explicit binomial valuation threshold. [MathOverflow](https://mathoverflow.net/questions/282159) · [First reduction](https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/mo-282159.R1.lean) · [Dyadic reduction](https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/mo-282159.R1.H2.R1.lean)

## Exact first ternary failures

Suppose $a\equiv3^k\pmod{3^{k+1}}$ and $3^{k+1}\mid d$, with $k\ge0$. The rational sequence stays in the 3-adic integers through $x_{N_k}$, and $x_{N_k+1}$ has negative 3-adic valuation, where
$$
N_k=3+3^2+\cdots+3^{k+1}=(3^{k+2}-3)/2.
$$
At $d=0$, this family alone excludes a set of positive initial values of natural density $1/2$.

A phase of level $r$ starts immediately after a boundary $B$ divisible by $3^{r+2}$, with $x_{B+1}/3^r\equiv1\pmod3$. The first phase has $r=k$ and $B=0$. Put $P=3^r$. While $x_n/P$ is a unit, $(x_n+d)/P\equiv x_n/P\pmod3$. At steps with $v_3(n)<r$, the increment $x_{n+1}-x_n$ is divisible by $3P$ in the 3-adic integers. At $n=B+P,B+2P$ the normalized unit $u=x_n/P\bmod3$ therefore evolves by $u\mapsto u+u^2/j$, for $j=1,2$. Its values are $1\mapsto2\mapsto1$. At $n=B+3P$, we have $n/(3P)\equiv1\pmod3$, so the increment has valuation $r-1$ and leading unit $1$. For $r>0$ it dominates the previous term and begins the next phase with $r-1$ and boundary $B+3P$, which is divisible by $3^{(r-1)+2}$. For $r=0$ the new term has valuation $-1$. Summing the successive boundary displacements gives $N_k$. At $d=0$, the disjoint seed classes have densities summing to $\sum_{k\ge0}3^{-k-1}=1/2$.

For every $k$, the step $N_k$ can also be the first failure of ordinary integrality at $d=0$. Choose $a$ divisible by the factor of $N_k!$ coprime to 3 and congruent to $3^k\bmod 3^{k+1}$. For any prime $\ell\ne3$, induction gives $v_\ell(x_i)\ge v_\ell(N_k!)-v_\ell((i-1)!)$ through $i=N_k+1$. At each preceding index the lower bound is at least $v_\ell(i)$, and the recurrence can lose at most $v_\ell(i)$ in that step. Thus only the ternary denominator can cause the first failure. The accompanying script reproduces the first five indices $3,12,39,120,363$ by exact divisibility checks with a decreasing factorial modulus.

## Density of candidate initial conditions

Let $G$ be the set of pairs $(a,d)\in\mathbb Z^2$, $a>0$, producing an integral orbit at every index. In the boxes $B_X=\{1,\ldots,X\}\times\{-X,\ldots,X\}$,
$$
\limsup_{X\to\infty}\frac{|G\cap B_X|}{X(2X+1)}
\le \frac{63}{64}\prod_{p\le1499}\left(1-\frac{b_p}{p^2}\right)
<3.44\cdot10^{-15}.
$$
The product runs over primes. The right side before rounding is approximately $3.4352405412261049\cdot10^{-15}$. The same bound holds in boxes with $0\le d<X$.

For each $p$, take every pair $(a,d)\bmod p$. Compute $z_1=a$ and $z_{j+1}=z_j(z_j+j+d)/j$ in the field $\mathbb F_p$ for $1\le j<p$. The integer $b_p$ counts pairs with $z_p(z_p+d)\ne0$. Reducing the first $p-1$ exact steps gives these same residues for any integral orbit. Reducing the $p$-th step then forces $z_p(z_p+d)=0$. The Lean theorem OMA.RecurrenceSieve.necessary formalizes this for signed values and offsets.

By the Chinese remainder theorem the fraction of residue pairs passing all these tests equals the product without the factor $63/64$. Every residue pair modulo this fixed product of primes has the same limiting frequency in $B_X$. At $p=3$, the prime-field test eliminates just $a=1,d=0\bmod3$, leaving $8/9$. The disjoint ternary classes proved above instead have two-coordinate density $\sum_{k\ge0}3^{-2k-2}=1/8$, leaving at most $7/8$. Intersect the other prime conditions with finitely many ternary tests and take the limit to replace $8/9$ by $7/8$, giving the multiplier $63/64$.

Two C++ implementations agree on all 239 consecutive prime rows through 1499. The first merges forward trajectories, preserves their multiplicities and computes inverses from the Euclidean recurrence. The second follows each seed with memoization, computes inverses by repeated squaring and independently verifies that the file lists the consecutive primes. The Python script verify_bounds.py computes the product and comparisons with exact fractions. The density argument and the ternary obstruction are ordinary mathematical proofs; the numerical rows have independent finite checks.

## Dyadic divisibility from recent steps

For any $e$ below let $m=2^e$. For every positive multiple $n$ of $m$, every offset $d$, and every integer sequence satisfying the recurrence just at indices $n-j,\ldots,n-1$, the indicated history forces $m\mid x_n(x_n+d)$.

| $e$ | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| $j$ | 1 | 1 | 3 | 3 | 7 | 23 | 23 | 47 | 47 | 111 |

To check an entry, begin with $F_0=\{z\bmod m:z(z+d)\not\equiv0\bmod m\}$. For $t\ge1$, let $F_t$ consist of the $x$ with $x(x-t+d)\equiv-tz\bmod m$ for at least one $z\in F_{t-1}$. An actual failing endpoint forces $x_{n-t}\in F_t$. The table records the least $t$ at which $F_t$ is empty for every offset. Minimality refers to paths in the modular transition system; true integer histories could require fewer steps. Independent forward and backward solvers agree on every entry. The Lean theorem OMA.DyadicWindow.suffix_divides proves the general implication for natural-number histories, and Lean's finite computations verify the entries through $m=64$. The modular argument applies directly to signed integers too.

## Reproduction

Use a C++17 compiler and Python 3. From this directory run

~~~sh
c++ -std=c++17 -O3 odd_sieve.cpp -o odd_sieve
./odd_sieve 1500 > reproduced.txt
cmp reproduced.txt sieve1500.txt
c++ -std=c++17 -O3 verify_sieve.cpp -o verify_sieve
./verify_sieve sieve1500.txt
python3 verify_bounds.py
python3 local_window.py 10
c++ -std=c++17 -O3 check_windows.cpp -o check_windows
./check_windows
~~~

LocalWindow.lean, Window64.lean, PrimeSieve.lean and BoundsAudit.lean use Lean 4.33.1 with Mathlib. Compile the first three under the module names matching their filenames, then run

~~~sh
leanchecker LocalWindow
leanchecker Window64
leanchecker PrimeSieve
lean BoundsAudit.lean
~~~

The script verify_lean.sh automates these steps in a configured Lean 4.33.1 Mathlib environment. For example, run it with lake env sh /path/to/verify_lean.sh from the Mathlib project directory. The finite Lean computations use kernel reduction.
