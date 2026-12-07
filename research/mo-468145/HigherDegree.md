# Polynomial companions of a linear matrix pencil

Let $P=sA+tB$ have coefficients in $M_3(\mathbf F_q)$, and let $r\ge0$. Allow the second pencil $X$ to be any homogeneous matrix polynomial of degree $r$ in $s,t$. Dehomogenization identifies these with matrix polynomials in one variable of degree at most $r$. The number of $X$ satisfying $[P,X]=0$ is $q^{e_r}$, with the following exponents. The classification and exact multiplicities of the first pairs $(A,B)$ are those of [the size-three point count](AllPencils.md).

| First pair | $e_r$ |
|---|---:|
| Scalar pair | $9(r+1)$ |
| Commuting pair of fiber dimension 10 in degree one | $5(r+1)$ |
| Commuting pair of fiber dimension 6 in degree one | $3(r+1)$ |
| Any pair of fiber dimension 8 in degree one | $5r+3$ |
| Noncommuting, noncontained line with degeneracy degree $\delta\in\{0,1,2\}$ | $2r+1+\max(0,r-1+\delta)$ |

In particular, the number of ordered $(A,B,X)$ over every finite field is obtained by multiplying the size of each stratum by its stated power of $q$ and adding. For all $r\ge1$, the final row simplifies to $3r+\delta$. The theorem at $r=1$ is the Manin count.

**Proof.** For a scalar pair, each coefficient of $X$ is unrestricted. In the dimension-ten commuting case, scalar shifts give $P=\ell R$ for a nonzero linear form $\ell$ and a constant rank-one matrix $R$. Each coefficient of $X$ belongs to the five-dimensional centralizer of $R$.

In the dimension-six commuting case a geometric member of the pencil is cyclic. Over a field extension admitting this member, its three-dimensional centralizer is the common centralizer $Z(A,B)$. Its scalar extension is also the centralizer of the generic $P$, since the generic member is cyclic and commutes with $Z(A,B)$. Therefore $[P,X]=0$ means that all coefficients of $X$ belong to $Z(A,B)$. One way to see the coefficient assertion is to extend a basis of the common centralizer to a basis of the constant matrix space and read off the remaining coordinates of $X$ over the rational function field. Linear rank descends to the ground field.

For a dimension-eight pair use scalar shifts and, if necessary, transpose to write $P=u(s\varphi+t\psi)$ for a constant vector $u$ and independent covectors $\varphi,\psi$. Over the rational function field, the rank-one commutation identity forces $Xu=\alpha u$ and $(s\varphi+t\psi)X=\alpha(s\varphi+t\psi)$. The scalar $\alpha$ is a homogeneous degree-$r$ form, as can be seen from any nonzero coordinate of $u$. Write $X=\alpha I+Y$. The map $Y$ factors through the two-dimensional constant quotient by $ku$ and its two columns take values in the kernel of the polynomial row $(s\varphi+t\psi)$. Choose a constant output basis in which that row is $(s,t,0)$. Each column then has the form $(-th,sh,g)$, where $h$ has degree $r-1$ and $g$ has degree $r$. The space of forms of negative degree is taken to be zero. Each column contributes $r+(r+1)$ parameters and $\alpha$ contributes $r+1$, giving $5r+3$.

For the remaining lines use the coordinates and primitive polynomial tuple $U/G$ from the size-three proof. Writing $X$ modulo scalars in coordinates $(u,v,w_1,\ldots,w_6)$, the map to $(sv-tu,w_1,\ldots,w_6)$ surjects onto a degree-$(r+1)$ form and six degree-$r$ forms. Its kernel consists of $r+1$ scalar parameters and $r$ homogeneous degree-$(r-1)$ multiples of $P$. The tuple of a commuting $X$ is exactly a polynomial multiple of $U/G$, since the coordinates of $U/G$ are relatively prime. That multiplier must have degree $r-2+\delta$ and therefore contributes $\max(0,r-1+\delta)$ parameters. This proves the table.

## Independent checks

At $r=0$ the companion $X$ is constant. Fixing $X$ first shows that $A$ and $B$ are arbitrary elements of its centralizer. Thus the same total is independently given by

$$
\sum_{X\in M_3(k)}|Z(X)|^2=q^{15}+q(q-1)(q^2+q+1)^2(q^{10}-q^6)+q(q^{18}-q^6).
$$

This uses the single-matrix centralizer dimensions $3,5,9$ and their counts from the commuting calculation. The corresponding exponents of the table are $1,1,2,3,3,5,9$ in increasing order of the degree-one fiber dimensions $3,4,5,6,8,10,18$. The resulting totals at $q=2,3,4$ are $651{,}008$, $1{,}235{,}744{,}667$ and $281{,}479{,}020{,}544$.

An independent enumeration over $\mathbf F_2$ imposed every coefficient equation $[A,X_i]+[B,X_{i-1}]=0$, with $X_{-1}=X_{r+1}=0$. For every initial pair its exact nullity agreed with the table at $r=0,1,2,3$. The resulting totals are $651{,}008$, $6{,}078{,}976$, $606{,}015{,}488$ and $276{,}355{,}907{,}584$, respectively. [Verification program](higher_degree_check.py) · [Output](higher-degree.txt)
