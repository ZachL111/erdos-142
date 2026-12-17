# Lean 4 checks for higher-arity interpolation

Use the [pinned Lean 4.33.1 toolchain](lean-toolchain). Both files import only Init.
From the [paper directory](../), run

~~~
sh lean/check.sh
~~~

The script checks the toolchain version, compiles both source files, and
examines axiom reports for 18 theorems. The [recorded output](check-output.txt)
lists the standard Lean dependencies. The numerical checks use kernel reduction
on exact rational numbers. No external solver is required.

## [Algebra.lean](Algebra.lean)

Seven abstract results over commutative or linearly ordered rings cover
the chord coefficients, the arity charge, the suffix cancellation, the
partition-entropy estimate, the replica and bucket elimination including
error terms, and two results on positive quadratics. In the replica
elimination, the auxiliary coefficient is any upper bound on both
$2$ and $c\lambda_2$. The coefficient $r$ of the marginal deficit and the
block divergence is kept at $t/B_0$. The key requirements are
$r\le1$ and $\lambda_2 r\le1$.

## [Parameters.lean](Parameters.lean)

Eleven results cover the two rational parameter sets, the replica regimes,
the sign tests, contact constraints and contradictions, both sides of the
high cutoffs, all low edges and tails, and a negative control.

The low-edge test recomputes the quadratic using the values of the surplus
multiplied by $B$ at the left endpoint, midpoint and right endpoint.
After rescaling to $y\in[0,1]$, these three values $P,Q,R$ determine
$a y^2+b y+P$ with $a=2(P+R-2Q)$ and $b=R-P-a$. With $P,R>0$,
the test accepts if $a\le0$, $b\ge0$, $2a+b\le0$, or $b^2<4aP$.
The last theorem of the algebra file proves that these conditions imply
strict positivity across the interval. The [Python verifier](../verify.py)
uses the explicit coefficients in $B$ and checks every possible interior
minimum directly.

The manuscript justifies that the tested intervals exhaust all cases
and that each edge has the prescribed degree. The Lean files leave this
reduction, the analytic inequalities, and the final integer theorem to
the written proof.
