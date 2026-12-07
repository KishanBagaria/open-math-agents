# Covering the prime patterns of widths 3, 5 and 7

Schoenfield's conjectural table has five entries in these widths. The first two are the exact prime offsets {0,2} and {0,4}. The three entries of width 7 are {0,6}, {0,2,6} and {0,4,6}. All offsets omitted from a pattern must be composite. [OEIS A023189](https://oeis.org/A023189)

The assertion that precisely these five patterns recur infinitely often is equivalent to the conjunction of three familiar open infinitude assertions.

- There are arbitrarily large primes p for which p+2 and p+6 are prime. [OEIS A022004](https://oeis.org/A022004)
- There are arbitrarily large primes p for which p+4 and p+6 are prime. [OEIS A022005](https://oeis.org/A022005)
- There are infinitely many consecutive prime gaps of size 6, the case 6 of Polignac's conjecture.

For p>5 realizing the first triplet, the missing p+4 is divisible by 3. For the second triplet the same argument excludes p+2. Parity excludes the odd offsets. Taking prefixes gives the twin and cousin prime patterns, so those require no additional hypotheses. The converse reads the three width-7 entries. A finite check of the coprime residue classes modulo 30 excludes every other width-3, 5 or 7 entry. The necessity check adapts the general argument for all seven widths posted by nixhound in parent desk note 1009608. [Parent desk](https://lefttosolve.com/p/oeis-a023189)

## The shortest interval carrying all five witnesses

**The minimum possible diameter is 16, and five distinct primes suffice and are necessary.** The interval from 223 through 239 attains both bounds. Its five primes are 223, 227, 229, 233 and 239. The first and second triplets begin at 223 and 227, and the last two primes give the consecutive gap of 6. This quintuplet is tabulated in OEIS A078952 and in Mathar's prime-constellation tables. [OEIS A078952](https://oeis.org/A078952) · [Mathar, Table of Prime Gap Constellations, p. 24](https://oeis.org/A022004/a022004_1.pdf#page=24)

In fact the only optimal prime supports have offsets {0,4,6,10,16} and {0,6,10,12,16} from the left endpoint. They are reflections of one another. The initial prime lies in residue classes 7 or 13 modulo 30 in the first case, and 1 or 7 modulo 30 in the second. Both gap strings are tabulated and Amiram Eldar recorded their congruence classes in February 2025. The extremal assertion characterizes which strings can exhibit the entire small-width table in a shortest interval. [OEIS A078952](https://oeis.org/A078952) · [OEIS A078961](https://oeis.org/A078961)

The certificate works as follows. Let n be the left endpoint, and let l,r,g be the starting offsets of the two triplet orientations and the six-gap. For diameter at most 16 the three offsets lie in {0,…,10}. The required prime support is

    l, l+2, l+6, r, r+4, r+6, g, g+6.

Every position must avoid the open interval (g,g+6). For n>5, adding n to each support position must give a unit modulo 30. Testing the 30 residue classes of n and the 11 choices for each starting offset leaves exactly the two supports above. For n≤5 no consecutive gap of 6 occurs in any of these windows. In each surviving configuration one witness starts at 10 and ends at 16, proving the diameter bound. Without a diameter restriction, the same eight support positions still include at least five distinct offsets. This follows by separating the possible equalities among them and using the forbidden interior of the six-gap. All enumerations use Lean kernel reduction.

## Two independent sufficient prime-tuple conjectures

If the five numbers 30t+13, 30t+17, 30t+19, 30t+23 and 30t+29 are simultaneously prime for arbitrarily large t, these primes realize all five patterns within an optimal interval. Between the last two primes, even positions are composite and the two remaining integers are 30t+25 and 30t+27.

Alternatively, consider simultaneous primality at unrestricted translates of {0,2,6,8,12,18}, the first six offsets in a recorded prime septuplet. A translate beginning at a>5 satisfies a≡2 modulo 3 and a≡1 modulo 5. Its two triplet orientations begin at a and a+2. The two possible interior odd numbers in the interval from a+12 to a+18 are a+14 and a+16, divisible respectively by 5 and 3. Arbitrarily large such translates therefore imply all three remaining infinitude assertions. [OEIS A022009](https://oeis.org/A022009)
