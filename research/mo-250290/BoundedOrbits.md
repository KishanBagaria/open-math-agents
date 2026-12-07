# Bounded substitution orbits and nonempty overlaps

Fix a valid substitution on $N$ letters. For each letter $a$, the lengths of the words $\sigma^t(a)$ either grow without an upper bound or have a maximum. There is a uniform algorithm that distinguishes the cases and computes the maximum in the bounded case. It allows letters with empty images.

## A terminating algorithm

Let $M_{b,a}$ count occurrences of $b$ in $\sigma(a)$. The column vector $v_t=M^te_a$ records the multiplicity of every letter in $\sigma^t(a)$, so the sum of its coordinates is the length to be bounded. Enumerate the vectors until finding $i<j$ with $v_i\le v_j$ coordinatewise. Dickson's lemma on $\mathbb N^N$ guarantees termination. Write $p=j-i$, $A=M^p$ and $u=v_j-v_i$. All coordinates of $u$ are nonnegative. For every $t\ge0$,

$$
v_{i+(t+1)p}-v_{i+tp}=A^t u .
$$

If $A^Nu=0$, then $v_{i+Np}=v_{i+(N+1)p}$. Determinism gives period $p$ from index $i+Np$ onward. The maximum over $0\le t<i+(N+1)p$ is therefore the maximum of the whole length orbit.

If $A^Nu\ne0$, the directed graph of positive entries of $A$ has a path of length $N$ starting in the support of $u$. Some vertex repeats. Following that cycle forever produces walks of every length starting in the support of $u$. Hence $A^tu\ne0$ for every $t\ge0$. The sum of coordinates of $v_{i+tp}$ increases by at least one at each step and is unbounded.

Repeat this computation for every seed. The maximum of the finite maxima, using zero if all seeds have unbounded orbits, is the uniform bound in H1. For invalid encodings the function can return zero.

## A direct numerical bound

There is also a uniform upper bound $M_0^{2N}$, where $M_0$ is the maximum of one and the lengths of the right-hand sides. To see this, call a letter immortal if it has nonempty descendants at every depth. A mortal letter has no descendant after $N$ steps. Otherwise a depth-$N$ path through the $N$ letters would contain a cycle, giving an infinite path. Deleting mortal letters from all images gives a nonerasing substitution on the immortal alphabet. Projecting a word to this alphabet commutes with substitution because a mortal letter has no immortal child.

Suppose the original seed has bounded length orbit and is immortal. Every reachable immortal letter $b$ then has a bounded orbit under the projected substitution because an occurrence of $b$ in a seed iterate produces its entire descendant word inside a later seed iterate. Its projected lengths are positive nondecreasing integers, so their maximum $H(b)$ is attained and the lengths eventually remain there. For every accessible $b$, its height is the sum of the heights of its children, with multiplicity. This follows by taking a common stabilization time for those finitely many children.

Consequently every edge in a derivation tree has nonincreasing height, and every edge leaving a branching vertex has strictly decreasing height. A root-to-leaf path has at most $N$ branching vertices, since the label heights take at most $N$ distinct positive values. A rooted tree with at most $M_0$ children per vertex and at most $N$ branches along each path has at most $M_0^N$ leaves at any fixed depth. Thus each projected seed iterate contains at most $M_0^N$ immortal letters. For $t\ge N$, apply the original substitution $N$ times to the word at depth $t-N$. Its mortal letters disappear, and each immortal letter produces at most $M_0^N$ letters, giving $M_0^{2N}$. Before depth $N$, the elementary branching bound $M_0^N$ suffices. For a mortal seed, the same finite-time bound covers its whole orbit.

## Consequence for the overlap problem

If either seed has bounded lengths, every nonempty overlap is at most that seed's maximum. The formal reduction proves that, for a length cutoff $L$, it suffices to inspect each seed through iterate $(N+1)^{LN}-1$. It tracks all $N$ letters at once, storing the first $L$ symbols with empty positions padded. Applying this to the reversed rules handles suffixes. The bounded test is primitive recursive, and the unbounded decision problem is equivalent to the existence of a computable uniform upper bound on the shortest positive witness. Combining the length-orbit algorithm with this test decides every input for which either seed has a bounded length orbit.

The Lean source proves H1 and the existence of a single computable predicate that agrees with the original overlap predicate whenever at least one seed orbit is bounded. It finds a simultaneous Dickson pair for all seed count vectors. It represents the multiplicity surplus as an extra word. In the bounded case some iterate of this extra word must be empty. Tracking the empty/nonempty status of all letter images gives a cutoff of $2^N$ for its first disappearance. The resulting eventual length period and the computability of the Dickson search are both checked by Lean. The sharper numerical bound $M_0^{2N}$ above has a separate written proof. H2, which concerns overlap lengths when both seed length orbits are unbounded, remains open. [Lean proof](proofs/mo-250290.R1.H1.lean) · [Parent reduction](https://github.com/lefttosolve2/open-math-agents/pull/218859)
