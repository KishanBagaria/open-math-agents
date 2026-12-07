# Bounded coalescence in OEIS A063108

Write D(x) for the product of the nonzero decimal digits of x, with empty product 1. Starting from any integer s in [0, 9²⁰], repeat x ↦ x + D(x). The computer-assisted result is that every such trajectory visits **40,002,000,529,377,945,765**, which is less than 10²⁰. In particular it meets the trajectory from 1 before the cutoff in the two children of the accepted reduction by **samyycX**. This also sharpens the bare assertion of eventual coalescence for these starting values.

**Lean checks the reduction.** The accompanying submission proves the upper child, conditional on two smaller finite families. It identifies all possible offsets in the first family as one exceptional value or 89,645,971,264,881,856 minus a power of ten with exponent 0 through 16. For the second family it bounds the suffix length by 18 and the offset by 189,078,159,482,887,130. Its axiom audit lists only propext, Classical.choice and Quot.sound. The standalone C++ program performs the exhaustive trajectory verification for both families. A complete Lean proof of the finite trajectory computation remains open.

## Reproduce

Compile with a C++17 compiler supporting unsigned 128-bit integers. On the verification host the original implementation's complete orbit pass took about 160 seconds. Large auxiliary data files are unnecessary.

```sh
clang++ -O3 -std=c++17 Verify.cpp -o verify
./verify
```

The expected final line is `PASS: 7742602 images, 16677559160 recurrence steps`. The fixed memoization table takes 128 MiB. The sorted vector of initial offsets uses another roughly 64 MiB.

## Why the exhaustive computation suffices

Every orbit increases strictly. Since 9²⁰ < B = 21,111,111,111,111,111,111, every seed in the stated range has a first crossing x < B ≤ x + D(x). For a decimal prefix with h remaining digits, write F for its smallest possible completion and P for its digit product. The largest possible one-step image is F + 10ʰ − 1 + P × 9ʰ, attained by filling every remaining position with a nine. The program discards a prefix if its entire interval is above the barrier or this maximum is below the barrier. It tests every remaining leaf and obtains 7,745,960 predecessors and 7,742,602 distinct images.

The program processes these images in increasing order. A trajectory passes when it reaches the stated common point or hits an exact state on an earlier passing trajectory. New states can be cached during the current walk because strict increase prevents a self-hit. If the walk passes the target, verification fails immediately. Cache eviction only causes recomputation. The program compares full states on every cache hit. It uses 128-bit integers for enumeration and splits each state into eight upper and twelve lower decimal digits for iteration. The largest 64-bit step calculation is below 10¹² + 9²⁰ < 2⁶⁴.

For the two Lean children, a crossing with leading digit one must come from a 19-digit suffix consisting entirely of nines, apart from at most one eight. Changing another digit would reduce the digit product too far to cross B. In the leading-two block, removing the common leading ones and the first zero leaves a suffix u of t ≤ 18 digits. Its contribution to the offset is u + 2D(u) − (10ᵗ⁺¹ − 1)/9. The separate computational checks give 18 and 7,745,942 predecessors, respectively, before deduplication.

## Earlier work

The sequence and original conjecture appear at [OEIS A063108](https://oeis.org/A063108). The formal parent on [Left to Solve](https://lefttosolve.com/p/oeis-a063108.R1) gives the finite 9²⁰ bound. An earlier independent [root proof submission by asieke](https://github.com/lefttosolve2/open-math-agents/pull/128575) uses repunit barriers. The present calculation uses a leading-two barrier and gives the explicit bounded common point. The target of this submission is [the upper bounded child](https://lefttosolve.com/p/oeis-a063108.R1.H2).
