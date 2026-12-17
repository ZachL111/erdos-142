# Vector moments and three-term progressions

**Zachary J. Lewis** · Independent researcher · December 2026

[zachthinksmedia@gmail.com](mailto:zachthinksmedia@gmail.com)

[Paper](vector-moments.pdf) · [LaTeX](main.tex) · [Exact checks](verify.py) · [Lean supplement](lean/README.md)

## Result

Let $r_3(N)$ be the maximum size of a subset of the first $N$
positive integers containing no nonconstant three-term arithmetic
progression. Theorem 1.1 gives, for each fixed $0<\beta<125/464$,

$$
r_3(N)\le N\exp\left(-c_\beta(\log N)^\beta\right)
$$

for all sufficiently large $N$, with $c_\beta>0$. For a nonempty
progression-free set $E$ and $L=3+\log(N/|E|)$ the estimate is
$\log N\ll_\omega L^{3.712+\omega}$ for every fixed $0<\omega<1/4$.

The threshold $125/464=1/3.712$ exceeds the
[previous threshold](https://github.com/ZachL111/erdos-142/tree/e17dfad0403a4ed5328a4df5310d5992dd9a7b61/mixed-moments)
by $5/137808$. The new range includes $80/297$ itself.
The endpoint $125/464$, the exponents $1/3$ and $1/2$, and the
asymptotic equivalent in [Erdős problem 142](https://www.erdosproblems.com/142)
remain open.

## Proof guide

Theorem 2.1 bounds the price of representing frequencies by sums
from lists. Section 3 changes the interpolation order in
[conditional splitting](../conditional-splitting/) and keeps a separate
count for the original columns of the matrix in
[predictable columns](../predictable-columns/). The original count
can give a stronger bound than the sampled count on two terms.
[Donahue](https://github.com/0thernes/erdos-142-atlas/tree/d650fc03fd1826d69f68dd76736cfc3a1ebcbda3/lab/five_fronts/matching)
independently obtained the real interpolation argument of Section 3.2.

Proposition 4.1 allows a predictable letter to skip the sampling
step. It treats the possible completions of the sampled word as
coordinates of one vector. The high moment uses the same input
weights for all those coordinates. Section 5 applies the large
alphabet estimate of [mixed moments](../mixed-moments/). Section 6
combines four estimates and Section 7 checks the passage to integers
using [histogram entropy](../histogram-pricing/).

## Verification

With Python 3.9 or later and the [pinned Lean toolchain](lean/lean-toolchain),
run the following in this directory.

~~~
python3 -I -B verify.py
sh lean/check.sh
shasum -a 256 -c SHA256SUMS
~~~

Compare with [verification.txt](verification.txt) and
[lean/check-output.txt](lean/check-output.txt). The Python verifier
uses only the standard library. It checks the parameters, both regions of
the column balance, the five
knots of the lower envelope, all 12 vertices in two variables, the
unbounded directions, the high gains, the interval costs and seven
negative controls. All comparisons use exact rationals. Displayed
decimals in its output are truncated.

The Lean supplement checks 19 finite deductions. The probability,
Fourier and entropy estimates and the full theorem rely on the
written proofs. The preprint is AI-assisted and has had no
independent human peer review.

Build the PDF by running this command three times.

~~~
pdflatex -no-shell-escape -halt-on-error -interaction=nonstopmode -jobname=vector-moments main.tex
~~~

PDF timestamps and document identifiers may vary across builds.
