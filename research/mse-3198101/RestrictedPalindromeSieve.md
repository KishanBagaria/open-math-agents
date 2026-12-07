# Almost primes among restricted-digit decimal palindromes

**Kishan Bagaria, with Codex.** December 7, 2026.

Fix the outer digits of a decimal palindrome of length $2k+1$ to be 3. At each paired position $j=1,\ldots,k-1$ choose a digit independently from $A_j\subseteq\{0,\ldots,9\}$, where $2,3\in A_j$ and $|A_j|\le4$. The center can use any nonempty digit set, including a prescribed single digit. Write $\mathcal A$ for the resulting integers and $X=|\mathcal A|$. All constants below are uniform in these choices.

**Theorem.** Put $T=100000$ and $D=10^{k/(3T)}$. For some absolute $c>0$, as $k\to\infty$,

$$\sum_{\substack{d\le D\\(d,10)=1}}\max_{b\bmod d}\left|\#\{n\in\mathcal A:n\equiv b\pmod d\}-X/d\right|\ll X\exp(-c\sqrt{k}).$$

For $z=D^{1/3}$, the number of $n\in\mathcal A$ with least prime factor at least $z$ is $\asymp X/k$. Each such $n$ has at most 1,900,000 prime factors counted with multiplicity, for all sufficiently large $k$. In particular the number of primes is $O(X/k)$.

For the alphabet $\{0,2,3\}$ this gives $O(3^k/k)$ primes and $\gg 3^k/k$ rough palindromes. The four-digit alphabet $\{0,2,3,4\}$ gives the corresponding bounds with $4^k$. Prescribing center digit 4 retains one quarter of this family and gives the rough-number lower bound with a guaranteed 4. Every prime of the indicated width over either alphabet must have outer digit 3. Absolute finiteness of such primes and the original question about prime pairs remain open. [Original question](https://math.stackexchange.com/questions/3198101) · [Formal target](https://lefttosolve.com/p/mse-3198101.R1.H1)

## Fourier estimates

Use $e(u)=\exp(2\pi i u)$, and let $\|u\|$ be distance to the nearest integer. Write $F(\alpha)=X^{-1}|\sum_{n\in\mathcal A} e(\alpha n)|$ and $c_j=10^j+10^{2k-j}$. Each free position contributes $|\sum_{d\in A_j}e(d\alpha c_j)|/|A_j|$. For $s=|A_j|$, comparison of digits 2 and 3 gives squared modulus at most $1-4\sin^2(\pi u)/s^2$ at $u=\alpha c_j$. Since $\sin(\pi\|u\|)\ge2\|u\|$ and $s\le4$, the modulus is at most $\exp(-\|u\|^2/2)$. The fixed outer digits have modulus one and the center factor has modulus at most one.

For $1\le j\le k-2$, the identity $10c_{j+1}-c_j=99\cdot10^j$ and the triangle inequality on $\mathbb R/\mathbb Z$ give

$$\|99\alpha10^j\|^2\le101\big(\|\alpha c_j\|^2+\|\alpha c_{j+1}\|^2\big).$$

Consequently

$$F(\alpha)\le\exp\left(-\frac1{404}\sum_{j=1}^{k-2}\|99\alpha10^j\|^2\right).\tag{1}$$

We will also need $F(a/q)\ll\exp(-c_0 k/\log(2q))$ when $(a,q)=(q,10)=1$ and $q>1$. In a block of $L+2$ consecutive paired positions with $L=\lceil\log_{10}q\rceil$, take centered representatives $r_i$ of $a c_{j+i}$ modulo $q$. Set $v_i=10r_{i+1}-r_i$. If all $|r_i|<q/121$, then $|v_i|<q/11$. Since $v_{i+1}\equiv10v_i\pmod q$, their difference has modulus strictly less than $q$, and $v_{i+1}=10v_i$. When $q\nmid99$, the nonzero residue $99a10^j$ forces $v_0\ne0$. Thus $|v_L|\ge 10^L\ge q$, a contradiction. When $q\mid99$, $10^2\equiv1\pmod q$ and $c_j\equiv2\cdot10^j$ is a unit. Each nonzero centered residue has absolute value at least $1\ge q/99$. Each complete block therefore has $\|a c_{j+i}/q\|\ge1/121$ somewhere. Multiplying the single-digit modulus bound proves the claimed estimate. The accompanying Lean file verifies the integer block argument, mirror identity, and exceptional inverse.

## Farey points and decimal intervals

Take $2\le Q\le D$ and $L=\lceil\log_{10}(4Q^2)\rceil$. For sufficiently large $k$, $TL\le k-2$. Keep the first $T$ disjoint blocks, each with $L$ consecutive positions in (1). Write $C_s$ for the product of exponential weights in block $s$. Then $F(\alpha)\le\prod_s C_s\le T^{-1}\sum_s C_s^T$.

Sum over $Q\le q<2Q$, $(q,10)=1$, and primitive numerators $0<a<q$. At an individual block start $b$, multiplication by $10^b$ permutes the primitive numerators at each fixed $q$. The original reduced fractions in $[0,1)$ are distinct. The subsequent map $u\mapsto99u\bmod1$ has at most 99 preimages per image. Its images, as reduced fractions, have denominators below $2Q$. Distinct images are more than $1/(4Q^2)$ apart, by the nonzero numerator of their difference. Thus a half-open decimal interval of length $10^{-L}$ contains at most one distinct image.

For a decimal expansion chosen with trailing zeros at terminating rationals, each of its first $L$ digits in $\{1,\ldots,8\}$ contributes $\|10^j u\|\ge1/10$ at the corresponding position $j=0,\ldots,L-1$. The two remaining digits each contribute weight at most one. Summing over all length-$L$ decimal words therefore proves

$$\sum_{Q\le q<2Q\atop(q,10)=1}\sum_{0<a<q\atop(a,q)=1}F(a/q)\le99\big(2+8e^{-T/40400}\big)^L\le99\cdot3^L.$$

Here $T/40400>2.4>\log 8$. In particular the same sum with weight $1/q$ is $O(Q^{-\delta})$, where $\delta=1-2\log_{10}3>0$.

For $2\le q\le\exp(\eta\sqrt{k})$, the individual estimate bounds the weighted sum by $O(\exp(-c_1\sqrt{k}))$ on choosing the fixed $\eta>0$ sufficiently small. Indeed the number of primitive numerators divided by $q$ is at most one, and the individual saving exceeds $\exp(-2\eta\sqrt{k})$ after decreasing $\eta$. Above that threshold, summing the dyadic bounds gives $O(\exp(-c_2\sqrt{k}))$. Partial last dyadic intervals are bounded by the full positive sums.

Additive character orthogonality and the unique reduction of any nonzero fraction $h/d$ give, for every residue,

$$X^{-1}\left|\#\{n\in\mathcal A:n\equiv b\pmod d\}-X/d\right|\le\frac1d\sum_{q\mid d,\ q>1}\sum_{0<a<q\atop(a,q)=1}F(a/q).$$

Summing first over multiples $d$ of $q$ costs at most $(1+\log D)/q$. The polynomial factor is absorbed by the exponential saving. This proves the level-of-distribution estimate, including moduli divisible by 3 or 11.

## Applying the sieve

All members of $\mathcal A$ end in 3. Define the multiplicative function $g$ on squarefree integers by $g(2)=g(5)=0$ and $g(p)=1$ at every other prime. The main term for divisibility by $d$ is $Xg(d)/d$. If $2\mid d$ or $5\mid d$, both the actual count and its main term vanish. All remaining errors are covered by the theorem, and Mertens' product gives dimension one. Apply the upper and lower linear sieve with level $D$ and $z=D^{1/3}$. The lower sieve function is positive at 3. The accumulated remainder is $O(Xe^{-c\sqrt{k}})=o(X/\log z)$ by the theorem. Thus the count of surviving integers lies between two constant multiples of $X/\log z\asymp X/k$. For each surviving $n<10^{2k+1}$ we have $z^{\Omega(n)}\le n$, giving $\Omega(n)<9T(2+1/k)<19T$ for $k>9$. All prime members survive for large $k$. [Matomäki and Zuniga–Alterman, Lemma 2.5, *Weighted sieves with switching*](https://www.cambridge.org/core/journals/mathematical-proceedings-of-the-cambridge-philosophical-society/article/weighted-sieves-with-switching/986429394BA969687D48224E177E2F1C)

## Context and verification

The root desk note #1262400 by `thejaytang` proves a restricted prime upper bound $O(4^k/\log k)$. Col's estimate for full-alphabet palindromes, reproduced in Proposition 6.2 of Tuxanidy and Panario, supplies the model for comparing neighboring mirror frequencies. Their positive-level estimates and six-almost-prime theorem concern unrestricted base-$b$ palindromes. The present argument works with independently varying alphabets of at most four digits. The factor $2+8e^{-T/40400}<\sqrt{10}$ in the decimal interval count makes averaging over denominators possible. No claim of priority is made for the general harmonic-analysis or sieve methods. [Parent desk](https://lefttosolve.com/api/desk/board?problem=mse-3198101) · [Tuxanidy and Panario, §§1.2–1.3 and Proposition 6.2](https://arxiv.org/html/2307.16637v2)

Lean 4.33.1 checks the integer lemmas in `MirrorEscape.lean`. The file `FareyDigits.lean` also checks that two rational points in the same sufficiently short interval coincide and that summing the decimal-word weights gives $(2+8w)^L$ for rational $w$. The Fourier estimates, the assembly of the average over rational points, and the application of the linear sieve above are mathematical proofs in prose. `CheckRestrictedPalindromes.py` independently compares two exact modular counts for 2,187 and 16,384 fifteen-digit palindromes across thirteen moduli, and checks the interval and multiplicity bounds for three finite sets of reduced fractions.
