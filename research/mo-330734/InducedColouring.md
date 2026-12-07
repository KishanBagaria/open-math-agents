# A dense regime for Pálvölgyi’s induced edge-colouring problem

Dömötör Pálvölgyi asked whether every graph on $n=2m-1$ vertices admits a red–blue edge colouring such that each induced subgraph with at least $m$ edges uses both colours. [Original question](https://mathoverflow.net/questions/330734)

**Theorem.** Let $n=2m-1$, with $m≥1$, and $r=⌈n/10⌉$. If every $r$-vertex subset of $G$ induces at least $m$ edges, then the required colouring exists. In particular it exists whenever $110α(G)≤n$, where $α(G)$ is the independence number.

Take one colouring constraint for each set of at most $r$ vertices inducing at least $m$ edges. If all these constraints hold, a larger set also satisfies the condition because it contains $r$ vertices and those vertices already induce $m$ edges.

Let $B$ count subsets of size at most $r$. For $n≥128$, the binomial theorem gives $B8^{n-r}≤9^n$. The exact integer inequality $9^{40}<2^{127}$ and the bound $120r≤12n+108≤13n-20$ give

$$9^{40n}<2^{127n}≤2^{40(m-1)+120(n-r)}.$$

Consequently $B<2^{m-1}$. For odd $n<128$, the Lean proof evaluates the exact binomial sums. The only orders where $B≥2^{m-1}$ are 1, 3, 5, 7, 11, 13, 21, 23 and 31. At each one, a complete graph with $r$ vertices has fewer than $m$ edges, so the local-density premise is impossible. Under independent fair edge colours, a particular constraint fails with probability at most $2^{1-m}$. The sum of these probabilities is less than one, so a colouring satisfies every constraint. The Lean proof counts red edge sets explicitly.

For the independence-number criterion, let an $r$-vertex induced subgraph have $e$ edges. Turán’s theorem applied to its complement gives $r^2≤α(G)(r+2e)$. If $e<m$, then $2e<n$. Combining $110α(G)≤n≤10r$ with $r+2e<r+n≤11r$ would imply $110r^2<110r^2$. This contradicts $r>0$.

The reduction applies this result to the parent’s outstanding case $|E(G)|>4(m-1)$. A counterexample must lie in one of two regimes. It either has an independent set of size $r$, or it has $n/110<α(G)<r$ and an $r$-set inducing fewer than $m$ edges. The unrestricted conjecture is open. The parent's sparse and Euler-trail results are due to Ha-Yo-Han. An earlier desk note by samuelmichelich proves a sufficient condition in terms of the maximum degree of the complement and reports computational checks through nine vertices. Small independence number allows arbitrarily large maximum complement degree, as balanced complete multipartite graphs illustrate. [Parent reduction](https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/mo-330734.R2.lean)
