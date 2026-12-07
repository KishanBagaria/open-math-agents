# Power collisions ordered by their largest base

For real $X\ge3$, let $C(X)$ count the quadruples of integers $(a,b,x,y)$ satisfying

$$2\le b<a\le X,\qquad x,y\ge2,\qquad a^x-a=b^y-b.$$

**Theorem.** For every $\varepsilon>0$ there is a constant $C_\varepsilon$ such that $C(X)\le C_\varepsilon X^\varepsilon$ for every $X\ge3$. In particular the larger bases of prime-base collisions in OEIS A308394 form a set of exponent of convergence zero, even when counted with the multiplicity of their representations. This leaves open whether the positive values 6 and 2184 exhaust the prime-base collisions. [OEIS A308394](https://oeis.org/A308394)

**1. Exponent bound.** Write $A=a$, $B=\max(3,b)$ and $T=x/\log b$. Taking the ratio $u=b^y/a^x=1-(a-b)/a^x$ gives $0<u<1$, $y/\log a<T$ and

$$\log |u-1|=\log(a-b)-x\log a<-(x-1)\log a.$$

Apply the rational linear-forms estimate of Bugeaud and Luca, Lemma 3.4, with rationals $a,b$ and exponents $-x,y$. Their parameter $H$ can be taken to be $\max(3,x/\log B+y/\log A)\le\max(3,2T)$. Their constant for two rationals is absolute. Thus

$$T-\frac1{\log b}< C\frac{\log B}{\log b}\log\max(3,2T).$$

Here $1/\log b\le1/\log2$ and $\log B/\log b\le\log3/\log2$. Since $\log T/T\to0$, there is an absolute $K$ such that $T\le K$. It follows that $x\le K\log b$ and $y\le K\log a$. The condition $u\ne1$ follows from $a>b$ and is sufficient in the cited lemma. This step accommodates composite bases and bases with a common factor. [Bugeaud and Luca, *On Pillai’s Diophantine equation*, Lemma 3.4](https://nyjm.albany.edu/j/2006/12-12p.pdf#page=5)

**2. Curve count.** The function $t\mapsto t^k-t$ increases strictly on the integers $t\ge2$ for each $k\ge2$. Increasing the exponent at a fixed base also increases the value. Hence $x<y$. For each fixed pair $2\le x<y$, Mignotte and Pethő prove finiteness of all integral points of $U^x-U=V^y-V$ in Theorem 1. We also need its absolute irreducibility, established in the proof for $2<x<y$. For $x=2$, an independent check works for every $y\ge3$. As a quadratic in $U$, the discriminant is $4V^y-4V+1$. For $y$ odd its degree is odd. For $y=2m\ge4$, a polynomial square with this leading term has square root $2V^m+R$ after choosing the sign, with $\deg R<m$. Unless $R=0$, its first correction has degree $m+\deg R\ge2$, whereas the actual correction has degree one. Hence the discriminant is never a square in $\mathbb C[V]$, nor in $\mathbb C(V)$ by unique factorization. The primitive quadratic is absolutely irreducible. [Mignotte and Pethő, *On the Diophantine equation $x^p-x=y^q-y$*, Theorem 1 and its proof](https://mat.uab.cat/pubmat/fitxers/download/FileType%3Apdf/FolderName%3Av43%281%29/FileName%3A43199_08.pdf)

For an integral affine plane curve of degree $d$, the uniform estimate of Castryck, Cluckers, Dittmann and Nguyen bounds its integral points of sup-norm at most $X$ by $c d^3 X^{1/d}(\log X+d)$ with an absolute $c$. Our curves have total degree $d=y\le K\log X$. Fix an integer $D\ge3$. Summing the finitely many complete solution sets with $d<D$ contributes a constant $M_D$. For $d\ge D$ the estimate is $O((\log X)^4 X^{1/D})$ per exponent pair. There are $O((\log X)^2)$ pairs. Therefore

$$C(X)\le M_D+O((\log X)^6 X^{1/D}).$$

Take $D>2/\varepsilon$ and absorb the logarithms. This proves the theorem. For $s>0$, the solutions with $2^j\le a<2^{j+1}$ contribute $O_s(2^{-js/2})$ to $\sum a^{-s}$ by applying the result with $\varepsilon=s/2$. Summation proves the convergence claim. [Castryck, Cluckers, Dittmann and Nguyen, *The dimension growth conjecture, polynomial in the degree and without logarithmic factors*, Theorem 3](https://rcluckers.perso.math.cnrs.fr/prints/Cast-Cl-Ditt-Nguy.pdf#page=5)

The estimate combines published theorems. The constants from the fixed-exponent finiteness argument above are qualitative. For context, Bugeaud and Luca also discuss earlier finiteness theorems for Pillai's equation when some of its parameters are fixed. [Bugeaud and Luca, §1–2](https://nyjm.albany.edu/j/2006/12-12p.pdf)

**A fixed smaller base.** If $b$ is fixed, Step 1 gives only finitely many possible exponents $x$ of the larger base. For each such $x$, Mignotte and Pethő's discussion of a fixed smaller exponent and fixed opposite base applies to $a^x-a+b=b^y$. Their application of Shorey and Tijdeman's Theorem 10.1 effectively bounds $a$ and $y$ in terms of $(b,x)$. Thus all partners of any fixed smaller integer base form a finite set, including partners of a composite base. The normalized exponent bound can itself be made effective using the effective constants in Matveev's two-log estimate. [Mignotte and Pethő, §1, case 3](https://mat.uab.cat/pubmat/fitxers/download/FileType%3Apdf/FolderName%3Av43%281%29/FileName%3A43199_08.pdf#page=3)

**Lean companion.** `PowerCollisionDensity.lean` contains the finite ordered incidence count, the strict ordering of the exponents, the specialization of the rational logarithmic lower bound, the sum over exponent pairs and the absorption of logarithms. Its theorem `OMA.PowerCollisions.collision_growth_of_published_inputs` states the three literature inputs as hypotheses and proves the bound simultaneously for every integer base bound $X\ge3$ and every auxiliary exponent cutoff. A logarithmic cutoff captures all actual collisions. The companion also proves `prime_partner_bound`, an unconditional finite inequality. Given a smaller base $p>1$ and a finite set of larger prime partners $q$, each satisfying $q\mid p^r-1$ for some $1\le r\le K$, there are at most $1+\cdots+K$ such partners. Their product divides $\prod_{r=1}^K(p^r-1)$ and is at least $p$ raised to the number of partners.
