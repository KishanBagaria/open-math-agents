# Clearing a denominator of seven in a three-dimensional integral frame

Let W be an integral 3-by-3 matrix such that WᵗW = WWᵗ = 49p²I, where p is any integer. There is an integral matrix R with RᵗR = RRᵗ = p²I such that, for every integer vector e satisfying 7 | We coordinatewise, there is an integer vector f with

```
f·f = e·e,     Rf = We/7.
```

The same R works for every eligible e. In particular, if e is a vertex of the cube with coordinates ±1, then so is f, since the integer triples of squared length three have three coordinates of absolute value one.

## Construction

If every entry of W is divisible by seven, take R = W/7 and f = e. Otherwise work first over the field with seven elements. Both the rows and the columns are isotropic, and all distinct rows are orthogonal. A nonzero isotropic triple has no zero coordinate because −1 is a quadratic nonresidue. One nonzero entry therefore forces every entry of W to be nonzero, first along its column and then along every row.

Normalize the first row to (1,y,z). Since the nonzero squares modulo seven are 1, 2, and 4, the possible ordered pairs are (±2,±3) and (±3,±2). For each of these eight pairs the only isotropic line perpendicular to (1,y,z) is its own line. Thus every row of W belongs to that line.

The integral matrix

```
     3  -2   6
B₀ = 6   3  -2
    -2   6   3
```

satisfies B₀ᵗB₀ = B₀B₀ᵗ = 49I. Its columns span the line (1,2,−3) modulo seven. Independently changing the signs of the last two rows, and optionally interchanging them, realizes all eight lines. Choose B from this family so its column line is the row line of W.

For a row w of W and a column v of B, choose an integer c in {1,…,6} for which w ≡ cv modulo seven. Both w·w and v·v are divisible by 49, as is (w−cv)·(w−cv). Subtraction gives 49 | 2c(w·v). Since 2c is coprime to 49, the matrix R = WB/49 is integral. Its two Gram identities follow by multiplication.

For every eligible e, the common line is perpendicular to e modulo seven. Therefore f = Bᵗe/7 is integral. The identity BBᵗ = 49I now gives both f·f = e·e and Rf = We/7.

Taking W = LQ proves closure of cube images under L/7 whenever L has both Gram matrices 49I and Q has both Gram matrices p²I. The construction also works when seven divides p.
