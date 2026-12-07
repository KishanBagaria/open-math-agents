# Hurwitz Hecke sums on the sphere

Let $\mathcal O$ be the Hurwitz order in the Hamilton algebra. Identify $S^2$ with the pure real quaternions of norm one and put $R_\gamma(x)=\gamma x\gamma^{-1}$. For each odd prime $p$, choose representatives $C_p$ for left multiplication by $\mathcal O^\times$ on the elements of reduced norm $p$. On functions invariant under the Hurwitz units,

$$
T_p f(x)=\sum_{\gamma\in C_p}f(R_\gamma x)
       =\frac1{24}\sum_{N\gamma=p} f(R_\gamma x).
$$

Left multiplication is free and leaves the summand unchanged. There are $24(p+1)$ norm-$p$ elements by the Hurwitz norm count, so $T_p1=p+1$. The operator preserves each harmonic degree, is self-adjoint and admits an orthonormal simultaneous Hecke eigenbasis. [Sanchez Garza, §1, p. 3](https://arxiv.org/pdf/2509.24874v2#page=3) · [Hurwitz norm count, Journal of Integer Sequences 27, §2](https://cs.uwaterloo.ca/journals/JIS/VOL27/McNew/mcnew6a.pdf#page=4)

For an $\mathcal O^\times$-invariant simultaneous eigenfunction of degree $\ell>0$ with $T_p$ eigenvalue $\lambda_p$, Eichler's correspondence gives a holomorphic level-2 newform of weight $2\ell+2$. Its classical $p$-th Hecke eigenvalue is $p^\ell\lambda_p$ for every odd $p$. Deligne’s theorem bounds its modulus by $2p^{(2\ell+1)/2}$, giving

$$
\|T_p\|_{H_\ell^{\mathcal O^\times}\to H_\ell^{\mathcal O^\times}}\le 2\sqrt p.
$$

The same bound holds on all mean-zero invariant functions by orthogonal harmonic decomposition. For the average $T_p/(p+1)$ the bound is $2\sqrt p/(p+1)$. Every odd prime is unramified at level 2. [Sanchez Garza, §2.1, p. 6, immediately after (6)](https://arxiv.org/pdf/2509.24874v2#page=6) · [Deligne, *La conjecture de Weil I*, Théorème (8.2)](https://www.numdam.org/item/PMIHES_1974__43__273_0/)

For $v\in\mathbb Z^3$ regarded as a pure quaternion, $pR_\gamma v=\gamma v\bar\gamma$ lies in $\mathcal O$ since the order is conjugation-stable and closed under multiplication. This quaternion has trace zero. Hurwitz coordinates are either all integral or all in $\mathbb Z+1/2$; consequently its three imaginary components are integers. Its squared Euclidean norm is $p^2\lVert v\rVert^2$. This argument also covers half-integral $\gamma$.
