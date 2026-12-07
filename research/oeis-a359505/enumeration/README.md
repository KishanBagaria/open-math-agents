# Smallest squarefree inverse pairs through one billion

For each prime `p ≤ 1,000,000,000` except 2, 3 and 11, there are integers `2 ≤ a ≤ b < p` with `ab ≡ 1 (mod p)`, both factors squarefree, and `gcd(a,b) = 1`. Every such prime admits a pair with `a ≤ 70`. The bound 70 is attained at exactly one prime, 413,928,679. Its first pair is (70, 301,576,609).

The interval contains 50,847,534 primes. The largest is 999,999,937. There are 50,847,531 witnessed primes in total, including 50,840,992 above 65,536 and 45,086,079 above 100,000,000. Tanner Bahora had previously reported two computational checks through 100,000,000, and a Lean proof for the finite child through 65,536. See [the project reduction](https://github.com/tannerbahora/open-math-agents/blob/9948b749f2b557e6ce4506cfa5569a5f5a58a220/reductions/oeis-a359505.R1.lean) and [the earlier finite child](https://github.com/tannerbahora/open-math-agents/blob/e705e500b27a1ac59c3c4eadd87f9a429090de0e/proofs/oeis-a359505.R1.H1.lean).

For the reduction of [A359505](https://oeis.org/A359505), set `w=ab`. The bounds on the factors give `1<w<p²`. Coprimality makes the product squarefree. Every prime factor of the product divides a factor smaller than p, and `p | (w−1)`. The existing reduction handles 11 separately. This computation supplies a finite interval of witnesses. The companion analytic argument covers every prime at least 2^160. The remaining range is 10^9 < p < 2^160. See [the large-prime argument](../SquarefreeInversePairs.md).

## Reproduction

With a C++17 compiler, run in the directory containing the two source files:

```sh
c++ -O3 -std=c++17 -Wall -Wextra -pedantic search.cpp -o search
c++ -O3 -std=c++17 -Wall -Wextra -pedantic verify.cpp -o verify
./search 1000000000 witnesses.bin > search.log
./verify 1000000000 witnesses.bin > verify.log
shasum -a 256 witnesses.bin search.log verify.log
```

Expected SHA-256 digests:

```
ed4d6c774cf73fd3b2a85fd2b05ad90b6b10a20c2622e0088e5b0c464ed3a172  witnesses.bin
b63cee1939e21791a1eea3d219a37e9526c731d11597918069d84cc04bc3441c  search.log
563f056c7449895d919a6e2d166fb499c95ab1a33b3b225962ea2bb7be2bcf4d  verify.log
```

There is one unsigned LEB128 integer per prime in increasing order, giving the smallest eligible `a`, or zero for the three exceptions. The record maximum is 70 so this certificate has exactly 50,847,534 bytes. The files can be regenerated from the two text sources.

The generator sieves segmented ranges of odd numbers and marks nonsquarefree integers using prime-square multiples. It considers squarefree candidates in increasing order and solves `ab=1+tp` by tabulating `t` modulo `a`. If any prime other than the three designated exceptions were to need `a>512`, the generator would exit with an error.

The verifier builds its own unsegmented prime sieve, compares prime counts at checkpoints and reconstructs each partner by the extended Euclidean algorithm. It checks bounds, the product congruence and the gcd for each selected pair. It exhausts all pairs for the three exceptions. For every smaller candidate that passes the bounds, gcd and first-factor squarefreeness, it requires a square divisor of the partner. A separate pass over all integer-square multiples checks both the rejected and the selected partners. There were 37,084,430 smaller candidate pairs requiring a square divisor of the partner. The stable logs include the full histogram and all record highs.


## Formal components and the unbounded obstruction

[LeastFactor.md](LeastFactor.md) proves that the smaller factor is unbounded and gives a logarithmic lower bound for a sequence of primes. It also gives an explicit 31-digit prime at which the minimum is 71.

Lean 4.33.1 checks the general progression obstruction in [Obstruction.lean](Obstruction.lean). [InverseRecords.lean](InverseRecords.lean) verifies the exact minimum 70 at 413,928,679, the exact minimum 71 at the 31-digit prime, and the conversion of each admissible pair into a witness for the project reduction. It reuses the binary powering and Lucas verifier from the project's Underwood and fixed-multiplier work. The all-primes-through-one-billion enumeration was verified in C++. The infinite and quantitative prime assertions in the manuscript use published theorems of Dirichlet, Munsch and Shparlinski, Linnik, Xylouris, and the prime number theorem.

From this directory with the project's pinned Mathlib and Lean available, the source files can be checked in order:

```sh
export LEAN_PATH="$PWD:$LEAN_PATH"
lean -DautoImplicit=false -R . -o Obstruction.olean Obstruction.lean
lean -DautoImplicit=false -R . -o InverseRecords.olean InverseRecords.lean
lean -DautoImplicit=false -R . Audit.lean
python3 Record71.py
```
