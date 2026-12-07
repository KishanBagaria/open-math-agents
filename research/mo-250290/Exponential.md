# Exponential shortest overlaps for substitutions

For every integer (d\ge0), there is a nonerasing substitution on (2d+7) letters, with every rule of length at most four, whose two seed orbits have exactly one common nonempty prefix–suffix overlap. Its length is (2^d+2), and each seed first realizes it at iterate (d+1). One version makes the overlap equal to both entire iterates. A second makes it a proper prefix and a proper suffix in every realization. For example, (d=20) uses 47 letters and forces an overlap of 1,048,578 letters. This lower bound concerns the number of symbols in the shortest witness. The construction describes that witness succinctly.

The question and the use of two fixed boundary markers come from the original MathOverflow discussion, where domotorp used them to reduce equality of whole iterates to prefix–suffix overlap. The exponential lower bound uses these markers together with a pair of doubling chains. [MathOverflow 250290 and its comments](https://mathoverflow.net/questions/250290/question-about-combinatorics-on-words)

## Construction

Use two seeds, fixed letters (S,E,C), a terminal letter (T), and two disjoint chains (A_0,\ldots,A_{d-1}) and (B_0,\ldots,B_{d-1}). At level (d), write (A_d=B_d=T). The Lean encoding also includes one unused fixed symbol. For (j<d), replace (A_j) by two copies of (A_{j+1}) and (B_j) by two copies of (B_{j+1}). The terminal letter stays fixed. In the first version the seeds map to (SA_0E) and (SB_0E). In the second version they map to (SA_0EC) and (CSB_0E).

After (j+1) steps, the block in the left word contains (2^{\min(j,d)}) copies of (A_{\min(j,d)}). The right word has the corresponding block of (B)'s. Neither seed occurs in the other seed's orbit, so an overlap needs positive iterate indices. Its first letter must then be (S). The right word contains just one (S), which forces the overlap to be the whole right-hand block together with (S) and (E). Its second letter can agree with the left word's second letter only when both blocks have reached (T). Conversely, the word (ST^{2^d}E) occurs at iterate (d+1) on both sides. In the second version (C) lies immediately outside the overlap on each side.

## Verification

The companion Lean file imports the recorded problem statement. The theorem `OMA.WordOverlap.Examples.exponential_witness` verifies validity, nonerasure, exact least length, the earliest possible indices, and both choices of properness. The theorem `overlap_unique` identifies the actual word. The theorem `rule_width` bounds every right-hand side by four. The kernel audit for each uses only propositional extensionality, classical choice and quotient soundness. [Lean source](Exponential.lean)
