# Lean checks for double compression

These files accompany *Double compression and three-term arithmetic progressions*.
Use [Lean 4.33.1](lean-toolchain) and run the following from the paper directory.

~~~
sh lean/check.sh
~~~

The script checks four standalone sources using only Lean's Init library.
It prints the dependencies of each public theorem and rejects unexpected
dependencies or warnings. The [recorded output](check-output.txt) contains
the results from the pinned toolchain.

## Finite spectral estimate

[Spectral.lean](Spectral.lean) treats a list of normalized squared singular
values. If the sixteenth powers of the singular values sum to at most
$r H^8$ with $H>0$, the entries of this list are $\sigma_j^2/H$. For up
to $r$ retained entries, their eighth powers sum to at most $r$. The
inequality $8x\le x^8+7$ bounds their sum by $r$. If there are exactly
$r>0$ such entries, each discarded entry below them is at most one.
Restoring the scale gives the trace bound $rH$ and the squared residual
bound $H$.

The theorem **occurrence_square** proves the finite weighted
Cauchy–Schwarz inequality for one real coordinate when the projected
rows are averaged over their occurrences. Its inputs are a list of
weight and value pairs with nonnegative weights.

## Algebra of the three estimates

[Compression.lean](Compression.lean) treats the logarithmic exponents in
a linearly ordered commutative ring. It checks the powers from restoring
the original row count, the two projection estimates, the choice of
the rank exponent, the weighted price at the intersection, the case
where the ordinary estimate suffices, and the averaged entropy inequality.
The last result collects the coefficients in the weighted low gain.
The entropy calculation omits asymptotic errors. Its hypotheses are the
limiting equalities and inequalities proved in the paper.

## Rational parameters and the full scalar ranges

[Parameters.lean](Parameters.lean) checks the rational parameters,
admissibility inequalities and coefficient tables by kernel reduction.
The scale factor $S=2{,}000{,}000$ makes the required lower bound
$S(2t+0.00002)=4{,}000{,}044$. The two positive common denominators
apply separately to the low and high gains.

[Gains.lean](Gains.lean) proves the resulting linear inequalities on
their full domains, including the unbounded parts. Its variables and
constants have the following interpretation.

* In **high_gain**, take $d$ to be $S$ times the predictability and
  $x=(d-4{,}572{,}520)_+$. The variables $u,v$ are the two weighted
  positive-part payments multiplied by $S$ and the high denominator.
  The proof needs only a lower bound by the corresponding affine
  expression for each payment and nonnegativity of the first.
* In **low_gain**, take $B,g$ to be the scaled slot and class exponents.
  The scaled coverage is $D=(10{,}282{,}800+3g-2B)_+$. The losses use
  $u=(B-5{,}141{,}400)_+$ and $v=(B-7{,}600{,}000)_+$. The cap is
  $10^6(g-286{,}203)\le500{,}001(B-4{,}855{,}196)$. The proof needs
  only this cap and $g\ge0$ on the slot variables.

For each positive part either zero or the linear branch supplies its
value. The proofs allow either branch in the stated disjunctions and
use linear lower bounds where the coefficient is positive.

## Scope

The files formalize selected inequalities and the arithmetic of the
collected gains. The connection between the paper's notation and these
inputs is given above. The proof of the analytic singular-value budget,
sampling, Fourier estimates, entropy bounds, asymptotic limits and
integer transfer remains in the written argument. The files do not
constitute a formal proof of the progression theorem.
