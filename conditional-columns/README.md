# Conditional columns and three-term progressions

**Zachary J. Lewis** · Independent researcher · December 2026

[zachthinksmedia@gmail.com](mailto:zachthinksmedia@gmail.com)

[Paper](conditional-columns.pdf) · [LaTeX](main.tex) · [Exact checks](verify.py) · [Lean supplement](lean/README.md)

## Result

Let $r_3(N)$ be the maximum size of a subset of the first $N$
positive integers containing no nonconstant three-term arithmetic
progression. Theorem 1.1 gives, for each fixed $0<\beta<10000/37109$,

$$
r_3(N)\le N\exp\left(-c_\beta(\log N)^\beta\right)
$$

for all sufficiently large $N$, with $c_\beta>0$. For a nonempty
progression-free set $E$ and $L=3+\log(N/|E|)$ the estimate is
$\log N\ll_\omega L^{3.7109+\omega}$ for every fixed $0<\omega<1/4$.

The threshold $10000/37109=1/3.7109$ exceeds the
[previous threshold](https://github.com/ZachL111/erdos-142/tree/0db5a7a6746c930242b1b10e13adc8d1f0c8e784/vector-moments)
by $1375/17218576$. The range includes $125/464$ itself.
The endpoint $10000/37109$, the exponents $1/3$ and $1/2$, and the
asymptotic equivalent in [Erdős problem 142](https://www.erdosproblems.com/142)
remain open.

## Proof guide

Theorem 2.1 bounds the price of representing frequencies as sums
from lists. Lemma 3.1 uses an unordered record of translates to
erase positions in a physical representation. This controls the
total excess in the cover sizes under the original law.

Section 4 combines thirteen estimates from
[multiscale restriction](../multiscale-restriction/) with the
last split of the lists in [vector moments](../vector-moments/).
Proposition 5.1 refines the column estimate at that split.
Conditioning on the weighted log probabilities of letters improves
both the single-word and paired moment estimates. This incurs a cost
on every high predictor and on the omitted information.
The real-order interpolation used in Section 5.3 was also obtained
independently by [Donahue](https://github.com/0thernes/erdos-142-atlas/tree/d650fc03fd1826d69f68dd76736cfc3a1ebcbda3/lab/five_fronts/matching).

Section 6 gives an exact certificate across all fifteen labels.
The bounds use $0\le d\le B$ at intermediate labels, as follows from
the definition of the predictor. The last label permits all $d\ge0$.
Section 7 accounts for the integer interval using
[histogram entropy](../histogram-pricing/).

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
uses only the standard library. It checks the two projection cases,
all sixteen weights, the 226 evaluations for labels 1 through 14,
29 tests for label 15, the unbounded directions, the interval costs
and nine negative controls. All comparisons use exact rationals.
Displayed decimals in the output are truncated. It also reconstructs
the integer data block in [Gains.lean](lean/Gains.lean).

The Lean supplement checks 28 deductions. The entropy estimates,
Fourier analysis, sampling and reduction to the finite tests rely on
written proofs. This AI-assisted preprint has had no independent
human peer review.

Build the PDF by running this command three times.

~~~
pdflatex -no-shell-escape -halt-on-error -interaction=nonstopmode -jobname=conditional-columns main.tex
~~~

PDF timestamps and document identifiers may vary across builds.
