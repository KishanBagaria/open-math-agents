# How often small quartic inputs suffice in A270559

Let A(X,B) count the positive integers n ≤ X that can be written as x⁴+x³+y²+z(z+1)/2 with |x| ≤ B, y ≥ 0 and z > 0. Uniformly for X ≥ 3 and integral B ≥ 1,
$$
 A(X,B) \ll (2B+1) X / \sqrt{\log X}.
$$
Consequently, if B(X) is little-o of √log X, the proportion of n ≤ X admitting such a representation tends to zero. The denominator counts all positive integers up to X, so this conclusion holds independently of Sun's universality conjecture.

For any allowed x, put s=x⁴+x³. This is nonnegative for every integer x. For n with the displayed representation, the integer m=8(n−s)+1 is positive, at most 8X+1, and equals (2z+1)²+2(2y)². Given s and m one recovers n uniquely as s+⌊m/8⌋. There are at most 2B+1 possible shifts. Hence A(X,B) is bounded above by 2B+1 times the number of distinct values of a²+2b² in [0,8X+1]. The formal proof even permits x=0 and z=0. [Lean proof](Frequency.lean)

Bernays' theorem gives a positive constant C such that the number of positive values of the primitive positive definite binary form a²+2b² up to T is asymptotic to CT/√log T. Its discriminant is −8. Substitution into the finite estimate proves the claim. [Moree, “Counting numbers in multiplicative sets”, discussion of Bernays' theorem](https://archive.mpim-bonn.mpg.de/id/eprint/3346/1/preprint_2011_65.pdf#page=12)
