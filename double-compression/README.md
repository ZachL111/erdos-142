# Double compression and three-term arithmetic progressions

**Zachary J. Lewis** · Independent researcher · December 2026

[zachthinksmedia@gmail.com](mailto:zachthinksmedia@gmail.com)

[Paper](double-compression.pdf) · [LaTeX](main.tex) · [Exact checks](verify.py) · [Lean supplement](lean/README.md)

## Result

For every fixed $0<\beta<1/3.7138=5000/18569$ and all sufficiently large
$N$, Theorem 1.1 gives

$$
r_3(N) \le N\exp\left(-c_\beta(\log N)^\beta\right)
$$

with $c_\beta>0$. For a nonempty three-term-progression-free set $E$
in the first $N$ integers, write $L=3+\log(N/|E|)$. For every fixed
$0<\omega<1/4$ the underlying estimate is

$$
\log N \ll_\omega L^{3.7138+\omega}.
$$

The range includes $7/26$ itself. The endpoint $5000/18569$, the
targets $1/3$ and $1/2$, and the asymptotic equivalent in
[Erdős problem 142](https://www.erdosproblems.com/142) remain open.

| Paper in this collection | Range of fixed exponents |
|---|---:|
| [Replica-permutation shuffling](../replica-permutation/) | $\beta<1/3.7338$ |
| [Higher-arity interpolation](../higher-arity-interpolation/) | $\beta<1/3.73183$ |
| [Multiscale restriction](../multiscale-restriction/) | $\beta<1/3.7227$ |
| [Histogram entropy](../histogram-pricing/) | $\beta<7/26$ |
| Double compression | $\beta<1/3.7138$ |

## Proof

The paper works with the physical host and list representation of the
[replica-permutation paper](../replica-permutation/). Theorem 2.1 proves
a list-price inequality at rank exponent $A=1.7138$. Section 7 uses the
integer argument of the [histogram paper](../histogram-pricing/) with the
new physical estimate.

* Lemma 3.1 bounds the sixteenth powers of the singular values of a
  sampled tensor operator.
* Lemma 4.1 applies a return estimate to pairs of low words, keeping
  the Gram matrix of the coefficients.
* Proposition 5.1 projects the original phase matrix on the right
  and the sampled matrix on the left. Reversing the adaptive sampling law
  allows the estimate with both projections to use the original
  separated frequencies.
* Section 6 averages this inequality with two one-scale estimates
  from [multiscale restriction](../multiscale-restriction/). The least
  excess in the scalar calculation is $0.000028$.

## Verification

Run the following in this directory. The Python script uses only the
standard library and requires Python 3.9 or later. The Lean check uses
the [pinned toolchain](lean/lean-toolchain).

~~~
python3 -I -B verify.py
sh lean/check.sh
shasum -a 256 -c SHA256SUMS
~~~

Compare the outputs with [verification.txt](verification.txt) and
[lean/check-output.txt](lean/check-output.txt). The Python program
checks the exact rational parameters, the unbounded scalar domains
by vertices and slopes, two negative controls, 48 sampling cases
and the inequalities used in the interval deduction. The
[Lean supplement](lean/README.md) covers selected finite spectral,
algebraic and scalar estimates. The analytic estimates, asymptotic
arguments and full progression theorem rely on the written proofs.
This AI-assisted preprint has not undergone independent human peer
review.

To build the PDF run the following command three times.

~~~
pdflatex -no-shell-escape -halt-on-error -interaction=nonstopmode -jobname=double-compression main.tex
~~~

The supplied PDF may differ in timestamps and document identifiers
from a local build.
