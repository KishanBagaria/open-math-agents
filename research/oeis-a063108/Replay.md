# A bounded common orbit point for A063108

Let $D(n)$ be the product of the nonzero decimal digits, with $D(0)=1$, and let $F(n)=n+D(n)$. Take
$$B=21{,}111{,}111{,}111{,}111{,}111{,}111,\qquad M=40{,}002{,}000{,}529{,}377{,}945{,}765.$$

Every orbit starting at $0\le n<B$ visits $M$. The verification below consists of an elementary reduction and an exhaustive finite computation. It gives a bounded common point beyond the range needed by the project's existing induction for the full sequence. The Lean material covers the reduction, the maximal crossing value, and a small crossing family. The large orbit calculation is in C++. [OEIS A063108](https://oeis.org/A063108) · [Earlier root submission](https://github.com/lefttosolve2/open-math-agents/pull/128575)

## Enumerating every possible first crossing

Since $F(n)\ge n+1$, every starting integer below $B$ eventually makes a step $x<B\le x+D(x)$. The converse inclusion needed for enumeration is exact since one may start at $x$ itself. To enumerate all such $x$, represent numbers as 20-digit words padded at the left with zeros. For a prefix $a$ with $h$ digits left, the integers in its cell range from $a10^h$ to $(a+1)10^h-1$. Their digit products are at most $D(a)9^h$. Discard a cell when its least integer is already at least $B$, or when its largest integer plus that product bound is strictly below $B$. Subdivide every remaining nontrivial cell into its ten decimal children. At depth zero the test is exact. Thus the search loses no input and adds no spurious input.

The enumeration gives 7,745,960 crossing inputs and 7,742,602 different values of $x+D(x)$. The largest of those values is 21,350,851,717,672,992,088.

## Verifying the forward orbits

Replay.cpp independently enumerates all crossings, sorts and deduplicates their images, and advances every distinct image. A starting value passes when it reaches $M$ or an exact integer already known to reach $M$. Stored records contain the full integer. Two different values in the same hash slot can evict one another but cannot satisfy the equality test. Replay inserts a path's records only after that path succeeds. This gives an induction over the processed starts. Strict increase ensures that passing $M$ would be a failure.

The replay splits a value into two blocks of ten decimal digits, and each block into two five-digit pieces. Leading zeros carry weight one, so the product of the four table entries is the exact digit product. For a checked value at most $M$, the product is at most $4\cdot9^{19}$. Adding the low ten-digit block fits in an unsigned 64-bit integer. The prefix bounds use 128-bit integers. Build and run with the commands below. With no command-line arguments the run is exhaustive.

```sh
c++ -std=c++17 -O3 Replay.cpp -o Replay
./Replay
```

## Implication for the infinite sequence

The existing reduction by samyycX proves that the conjecture follows if all starts up to $9^{20}$ meet below $10^{20}$. Here $9^{20}<B$ and $M<10^{20}$. To recall the induction, suppose all starts through $N\ge9^k$ reach $U<10^k$. A starting integer below $10^k$ enters the interval beginning at $10^k$ with an offset at most $9^k$. An integer already in $[10^k,10^k+N]$ has offset at most $N$. With offsets below $10^k$ the leading 1 contributes factor one, so each such orbit reaches $10^k+U$. The new cutoff is $10^k+N$. Since $8\cdot9^k\le10^k$ for $k\ge20$, the cutoffs continue to cover $9^{k+1}$. This proves common-orbit membership for arbitrary positive starts. The earlier root submission by asieke uses a different repunit construction. Its recorded checker run ended when its runner was shut down. [Upstream induction](https://github.com/lefttosolve2/open-math-agents/blob/c9599d2fcb16bed818d8fb40c4cd117928899e56/reductions/oeis-a063108.R1.lean) · [Earlier checker log](https://github.com/lefttosolve2/open-math-agents/actions/runs/46332950018)

The final inference from the two finite crossing families to the infinite conjecture also compiles against the official parent. Its axiom audit lists the three standard axioms. [Conditional Lean theorem](lean/CommonPoint.lean) · [Audit](common-point-audit.log)

## An explicit infinite sequence of common points

Prefix $M$ with $j$ copies of the digit 1 to obtain $M_j$, retaining its original twenty decimal positions. Every nonnegative starting value at most $M_j-18,890,889,418,266,834,655$ reaches $M_j$. For $j=0$ the exhaustive computation gives this statement. Prefixing another 1 uses the exact translation in the previous argument, increasing both the common point and the covered cutoff by the same power of ten. Thus the distance between the common point and the last guaranteed starting value stays fixed, however large $j$ becomes. The induction with these explicit endpoints is also kernel-checked conditional on the finite base case. [Lean theorem](lean/ExplicitLandmarks.lean)
