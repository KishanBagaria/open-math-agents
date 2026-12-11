# A380414 through index 100,000

Every term from **1,110 through 100,000 is 4**, according to two independent exact computations. There are 98,891 terms in this interval. The first computation also agrees term for term with Paolo Xausa’s published table through 10,000. Whether the sequence stays at 4 for all larger indices remains open. [OEIS entry](https://oeis.org/A380414) · [Author’s table](https://oeis.org/A380414/b380414.txt)

## A shared tail and its sharp depth

With exactly 15 outer totients still to apply, every index in the interval has the same inner value, **108**. Applying the remaining operations to 108 yields 4. The shared depth is sharp. The tails at depth 16 for indices 1,110 and 1,141 are 104 and 80. Since the outer operations are deterministic, two distinct tails at depth 16 also prevent a common tail at any greater depth shared by the whole interval.

| Index | Tail with 16 levels left | Tail with 15 levels left | Final value |
|---:|---:|---:|---:|
| 1,109 | 198 | 226 | 8 |
| 1,110 | 104 | 108 | 4 |
| 1,141 | 80 | 108 | 4 |

## Two computations

The endpoint-by-endpoint evaluator saves the preceding trajectory. If the next trajectory reaches the same value at the same depth, its remaining outer steps agree and it reuses the saved result. It sieves totients by Euler’s product, with exact trial division above the sieve. Across the first 100,000 terms it counted 1 occurrence of 1, 2 of 2, 99,621 of 4, 81 of 6, and 295 of 8. [Endpoint evaluator](Adjacent.cpp)

The second evaluator uses a linear totient sieve and independently generates the prime powers. It groups endpoints into 773 overlapping blocks, each containing at most 129 consecutive indices. Working from right to left, it introduces a zero tail at each endpoint and propagates the set of possible tails. As soon as every member has the same tail, the evaluator records its depth and value. The blocks share endpoints, so the value at the first endpoint carries through the entire interval. Only four distinct pairs were needed.

| Shared depth | Shared tail | Blocks |
|---:|---:|---:|
| 15 | 108 | 3 |
| 86 | 2,400 | 53 |
| 347 | 8,640 | 716 |
| 786 | 39,072 | 1 |

Each of these four pairs reaches 108 at depth 15. The Python replay independently checks this using trial factorization. [Block evaluator](Blocks.cpp) · [773 block records](blocks.csv) · [Cross-check](CheckRun.py)

## Formal and computational checks

Lean proves the rule for transferring a common tail across a block and for carrying equality to every shallower level. The three rows of the boundary table use the project’s actual sequence definition. The 100,000-term calculation and the 773 block records were evaluated externally. [Block theorem](BlockSound.lean) · [Endpoint evaluation theorem](Endpoint.lean) · [Boundary cases](Boundary.lean)

To reproduce the two computations from this directory:

    c++ -std=c++17 -O3 Adjacent.cpp -o adjacent
    c++ -std=c++17 -O3 Blocks.cpp -o blocks
    ./adjacent 100000 terms.txt
    ./blocks 100000 local-blocks.csv
    cmp blocks.csv local-blocks.csv
    python3 CheckRun.py terms.txt local-blocks.csv

Pass the downloaded OEIS table to CheckRun.py with the optional --oeis argument to repeat the published-data comparison.
