# Prime powers in record Pell denominators

For a positive nonsquare integer $s$, let $f(s)$ be the least positive $y$ for which $x^2-sy^2=1$. A strict record at $s$ means that every smaller positive nonsquare has smaller $f$.

**Theorem.** The strict records whose value $f(s)$ is a prime power occur exactly at $s=2,5$, with values 2 and 4. More generally, if a strict record has $f(s)=q^a m$, with $q$ prime, $a\ge1$, and $1\le m\le2^h$, then
$$ s\le32(4h+32)^2. $$
The bound applies to every prime power divisor, including one for which $q$ also divides $m$. Thus for each fixed cofactor bound, one can list all such records after checking only finitely many radicands. The conjecture that a strict record radicand beyond 46 must be prime remains open. [Original question](https://math.stackexchange.com/questions/2161989)

## Earlier competitors

Set $D_e=8\cdot4^e$. Write $(x,y)$ for the fundamental solution at $D_e$. Starting at $(3,1)$, the fundamental solution at $4D_e$ is
$$ (x^2+D_ey^2,\;xy). $$
Both coordinates remain odd. To verify minimality, take a positive solution $(z,w)$ at $D_e$ with $w>y$. Multiplying $z+w\sqrt{D_e}$ by $x-y\sqrt{D_e}$ gives a positive solution $(u,v)$. Indeed $v=xw-yz>0$ follows by comparing squares, and $uw=zv+y>0$. Minimality gives $v\ge y$, hence $u\ge x$. From $w=xv+yu$ we obtain $w\ge2xy$. Every solution with denominator $t$ at $4D_e$ supplies an even denominator $2t$ at $D_e$, necessarily larger than its odd fundamental denominator. This proves the recurrence.

Since $x\ge2y$, induction gives $2f(D_e)\ge2^{2^e}$. For every $s>8$, choose $e$ so that $D_e<s\le4D_e$. If $s$ sets a strict record and $z=2^e$, then $2f(s)>2^z$ while $s\le32z^2$.

## Bounding the cofactor

Let $x^2-sb^2=1$ and $b=Qm$, with $Q$ a positive power of a prime $q$. For odd $q$, the factors $x-1,x+1$ cannot both contain $q$, so one is divisible by $Q^2$. For $q=2$, the halves $(x-1)/2,(x+1)/2$ are consecutive and their product is divisible by $(Q/2)^2$. Either way $Q^2\le2(x+1)$. Squaring $Q^2-2\le2x$, using the Pell equation, and cancelling $Q^2$ gives $Q^2\le4(sm^2+1)$. In particular $b^2\le4(s+1)m^4$.

For $z\ge32$, induction gives $528z^2\le2^z$. If $s>32(4h+32)^2$, the selected $z$ is larger than $4h+32$, and both $16(s+1)\le2^z$ and $m^4\le2^{4h}\le2^z$. This contradicts $(2b)^2>2^{2z}$.

## The exact prime-power list

Take $m=1$, so $b^2\le4(s+1)$. For $14\le s\le512$, the earlier value $f(13)=180$ exceeds this bound on $b$. For $s>512$, the chosen $z=2^e$ is at least 8. Now $b\le12z$ and $24z\le2^z$ by induction, so $f(D_e)\ge b$. For the remaining nonsquares through 13, the exact values are

| $s$ | 2 | 3 | 5 | 6 | 7 | 8 | 10 | 11 | 12 | 13 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| $f(s)$ | 2 | 1 | 4 | 2 | 3 | 1 | 6 | 3 | 2 | 180 |

The Lean proof verifies each table entry, including minimality, by checking the square predicate for every smaller positive denominator.

## Prior work and formalization

Lenstra's 2002 survey states that for all sufficiently large $e$ in a geometric family $d_0d_1^{2e}$, the regulator equals a constant multiple of $\sqrt d$. The unit argument above supplies the exact starting point and a denominator inequality for the particular family $8\cdot4^e$. Previous computations also identified the early record radicands. The theorems here concern the prime powers dividing their denominators and give an effective cutoff for bounded cofactors. [H. W. Lenstra Jr., *Solving the Pell Equation*, p. 185](https://e-l.unifi.it/pluginfile.php/881250/mod_resource/content/1/fea-lenstra.pdf#page=4) · [Record computations](https://sweet.ua.pt/tos/pell.html)

The companion Lean file imports the original project statement and Mathlib. Its principal theorems are **prime_power_records** and **bounded_cofactor_records** in namespace **OMA.PellRecordClassification**. The associated reduction of **mse-2161989.R2.H1** leaves the even and odd Pell-numerator cases open after the benchmark and cofactor exclusions.
