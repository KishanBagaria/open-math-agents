# Separation of the bases in a power collision

Suppose $2\le b<a$ and $a^x-a=b^y-b$, with both exponents at least two. Then $x<y$. If $g\ge2$ is any common divisor of $a,b$, we have the two unconditional inequalities

$$2b<a,\qquad g^2b^3<a^2(a-b).$$

Indeed $g^x$ divides both $a^x$ and $b^y$ and hence divides their positive difference $a-b$. Also $b^{x+1}\le b^y<a^x$. Multiplication gives

$$(gb)^x b<a^x(a-b).$$

If $a\le2b$, then $a\le gb$ and $a-b\le b$, contradicting the display. To get the cubic inequality, first suppose $gb\le a$. Then $g^2b^3\le a^2 b<a^2(a-b)$. Otherwise $gb>a$, so $(gb)^x\ge (gb)^2a^{x-2}$. Substitute in the display and cancel $a^{x-2}$.

There is also a finite test for any specified ratio $u/v$ in lowest terms. All positive base pairs on this ray are $(a,b)=(gu,gv)$. Since $g^x\mid g(u-v)$, only scales with $g^{x-1}\mid u-v$ can support a collision. In particular there are at most $\tau(u-v)$ candidate base pairs on that ray. For the known collision $15^2-15=6^3-6$, the primitive coordinates are $(5,2)$ and the scale $g=3$ attains $g^{x-1}=u-v$.

For arbitrary bases the logarithmic estimate $x\le K\log b$ from the companion gives the exponent-sensitive relation $y-x<K\log(a/b)$. Take logs of $b^y<a^x$ and subtract $x\log b$. This gives an absolute effective multiplicative separation because $y-x\ge1$. Earlier work provides explicit separation constants. Scott and Styer discuss Terai’s coprime bound, the provenance of its numerical constant, and Bennett’s general estimate $b\le2410(a-b)$ whenever two solutions exist. The inequalities above give the stronger $b<a-b$ when the collision bases have a common factor. [Scott and Styer, *On $p^x-q^y=c$ and related three term exponential Diophantine equations with prime bases*, introduction](https://homepage.villanova.edu/robert.styer/ReeseScott/2004JNTPaper/reesepapJNTversionpostreferee26April2011.pdf#page=2), [Bennett, *On some exponential equations of S. S. Pillai*](https://personal.math.ubc.ca/~bennett/B-CJM-Pillai.pdf)

`BaseSeparation.lean` imports `PowerCollisionDensity.lean`. Its theorem `noncoprime_separation` checks the integer inequalities directly, `ray_scales` checks the divisibility condition, and `log_separation` checks the exponent-sensitive bound assuming the cited logarithmic estimate in the form $x\le K\log b$.
