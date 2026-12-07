# How often can the quintic map have a full cycle modulo a prime?

For $f(X)=X^5+3$, the primes $p$ for which $f$ permutes $\mathbb F_p$ in one cycle have **upper natural density at most $0.119514507342$**. The exact bound is
$$
\frac34\left(\sum_{j=0}^5\frac{(-1)^j}{j!}\right)
\left(\sum_{j=0}^{10}\frac{(-1)^j}{2^j j!}\right)
\left(\sum_{j=0}^{40}\frac{(-1)^j}{3^j j!}\right).
$$
This product is the natural density of primes at which $f$ is a permutation and has no points of periods one, two or three. The original question of infinitely many full cycles remains open. [Project target](https://lefttosolve.com/api/problems/mo-368734.R1.H2) · [Fixed points and two-cycles](TwoCycleSieve.md)

## The forty cycles and their Frobenius actions

Write $D_3(X)=(f^3(X)-X)/(f(X)-X)$, where superscripts denote iteration. It is monic of degree 120. At each prime in the witness table the program checks that $D_3$ is squarefree and relatively prime to $f-X$. Any one such prime also proves separability and disjointness in characteristic zero. The 120 roots over $\overline{\mathbb Q}$ form forty triples. Galois commutes with $f$, embedding the splitting group in $C_3^{40}\rtimes S_{40}$.

For a good prime $q$, each orbit of arithmetic Frobenius on triples has a length $l$ and a rotation $t\in\mathbb Z/3$: on the points in that orbit, the $l$th Frobenius power is $f^t$. Frobenius commutes with $f$ so the rotation is independent of the chosen point. With $N(l,t)$ denoting the number of such orbits, for each $j=0,1,2$ one has
$$
\deg\gcd(D_3,X^{q^k}-f^j(X))=
\sum_{l\mid k}\ \sum_{(k/l)t=j\bmod 3} 3l\,N(l,t).
$$
The left counts precisely the geometric points satisfying the displayed equality; projection to triples proves the formula. Ascending induction in $k$ recovers every $N(k,t)$ from ordinary finite-field polynomial gcds. This also computes the rotation information that a factorization into irreducible polynomial degrees alone can lose.

| $q$ | Pairs $(l,t)$, with multiplicity |
|---:|---|
| 7 | $(3,1),(5,0),(32,0)$ |
| 11 | $(1,1),(39,1)$ |
| 13 | $(2,1),(3,2),(4,1),(4,1),(10,2),(17,1)$ |
| 17 | $(1,1),(2,1),(37,1)$ |
| 19 | $(1,1),(2,1),(8,1),(29,2)$ |
| 37 | $(40,2)$ |

The 40-cycle at 37 makes the projected group transitive. Squaring the permutation at 17 gives a 37-cycle. In a nontrivial block system both the size of a block and the number of blocks are at most 20. An element of order 37 could act neither on the blocks nor inside them. Thus the projection is primitive. The 37th power at 17 gives a transposition. The graph of the conjugate transpositions is connected by primitivity, so they generate $S_{40}$.

At 19, let $L=\operatorname{lcm}(1,2,8,29)=232$. The $L$th Frobenius power is a vector in the rotation kernel. An orbit $(l,t)$ contributes $l$ copies of $(L/l)t$ to this vector. There are thirty entries equal to 1 and ten equal to 2, with nonzero sum modulo three. The kernel is $S_{40}$-invariant. Subtracting a transpose of this vector produces a nonzero multiple of a difference of two coordinate vectors. Conjugates span the entire sum-zero hyperplane. Together with the original vector they span $\mathbb F_3^{40}$. This proves the full wreath product for the specialization $f=X^5+3$.

## Independence from the shorter periods

The compositum from periods one and two and $\mathbb Q(\zeta_5)$ has group $S_5\times(C_2^{10}\rtimes S_{10})\times C_4$. Its composition factors are copies of $C_2,A_5,A_{10}$. In particular none is cyclic of order three, and none is $A_{40}$. In any common quotient with the period-three group the image of the 3-elementary rotation subgroup must therefore vanish. A common quotient is now a quotient of $S_{40}$, and must have order at most two.

Record five quadratic characters in order: sign on fixed points, sign on two-cycles as pairs, sign on their twenty points, the quadratic character of $\mathbb Q(\zeta_5)$, and sign on the forty triples. At $q=7,11,13,17,37$ their rows are respectively 00111, 01100, 11110, 10011, 00011. They have rank five over $\mathbb F_2$. The sign on triples is independent of every quadratic character of the shorter-period compositum, excluding the only possible nontrivial intersection. Thus the full joint group is the direct product. The [earlier sieve](TwoCycleSieve.md) verifies the shorter-period group and its four characters.

In a full product $C_m^n\rtimes S_n$ a rational point appears precisely on a fixed cycle with rotation zero. Inclusion-exclusion gives $\sum_{j=0}^n(-1)^j/(m^j j!)$ for the probability of no such point. Chebotarev turns the conjugacy-invariant product proportion into the asserted prime density; the finite exceptional primes have density zero. [Chebotarev density theorem](https://websites.math.leidenuniv.nl/algebra/chebotarev.pdf)

## Reproduction

From the directory containing these files run:

```sh
python3 OrbitSieve.py
python3 CheckThree.py > replay.txt
python3 ThreeSieve.py replay.txt
```

[CheckThree.py](CheckThree.py) recomputes the six rows with polynomial long division and modular powering. [OrbitThree.cpp](OrbitThree.cpp) independently obtains the same rows by convolution and monic polynomial reduction. Compile it in C++17 mode and give it 37 as the prime limit to replay the short scan. [ThreeSieve.py](ThreeSieve.py) computes the witnesses, the five independent signs, and the exact rational density. [RotationModule.lean](RotationModule.lean) proves the general permutation-invariant subspace lemma in the rotation argument. The Galois and Chebotarev conclusions are proved above.
