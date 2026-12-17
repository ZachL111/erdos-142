# Mixed moments and three-term progressions

**Zachary J. Lewis** · Independent researcher · December 2026

[zachthinksmedia@gmail.com](mailto:zachthinksmedia@gmail.com)

[Paper](mixed-moments.pdf) · [LaTeX](main.tex) · [Exact checks](verify.py) · [Lean supplement](lean/README.md)

## Result

Let $r_3(N)$ be the maximum size of a subset of the first $N$
positive integers containing no nonconstant three-term arithmetic
progression. Theorem 1.1 gives, for each fixed $0<\beta<80/297$,

$$
r_3(N)\le N\exp\left(-c_\beta(\log N)^\beta\right)
$$

for all sufficiently large $N$, with $c_\beta>0$. For a nonempty
progression-free set $E$ and $L=3+\log(N/|E|)$ the estimate is
$\log N\ll_\omega L^{3.7125+\omega}$ for every fixed $0<\omega<1/4$.

The threshold $80/297=1/3.7125$ exceeds the
[previous threshold](https://github.com/ZachL111/erdos-142/tree/d747596743effbbdb96fe55858a8ac78c483f1c5/predictable-columns)
by $560/22054329$. The new range includes $20000/74257$ itself.
The endpoint $80/297$, the exponents $1/3$ and $1/2$, and the
asymptotic equivalent in [Erdős problem 142](https://www.erdosproblems.com/142)
remain open.

## Proof guide

Theorem 2.1 bounds the price of representing frequencies by sums
from lists. Section 3 adapts [multiscale restriction](../multiscale-restriction/)
and [predictable columns](../predictable-columns/) to the same
packed distribution. A moment of the number of rank words permits
a higher probability threshold in the column argument.

Proposition 4.1 compares two moments after replacing the random
lists by centered terms and conditional means. The sampling rule
ensures that successful insertions survive deleting other lists.
Proposition 5.1 groups the large alphabets into one letter. It
uses separate signed counts for the centers of groups and for
the letters within each group. Section 6 combines these four
estimates. Section 7 checks both cases of the passage to integers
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
uses only the standard library. It checks the parameters, the five
knots of the lower envelope, all 12 vertices in two variables, the
unbounded directions, the high gains, the interval costs and four
negative controls. All comparisons use exact rationals. Displayed
decimals in its output are truncated.

The Lean supplement checks 15 finite deductions. The probability,
Fourier and entropy estimates and the full theorem rely on the
written proofs. The preprint is AI-assisted and has had no
independent human peer review.

Build the PDF by running this command three times.

~~~
pdflatex -no-shell-escape -halt-on-error -interaction=nonstopmode -jobname=mixed-moments main.tex
~~~

PDF timestamps and document identifiers may vary across builds.
