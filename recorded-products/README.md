# Weighted sampling for three-term progressions

**Zachary J. Lewis** · Independent researcher · December 2026

[Paper](recorded-products.pdf) · [LaTeX](main.tex) · [Exact verifier](verify.py) · [Lean supplement](lean/README.md) · [Checksums](SHA256SUMS)

## The bound

Let $r_3(N)$ be the largest size of a subset of $\{1,\ldots,N\}$
with no nonconstant three-term arithmetic progression.
For every fixed $0<\beta<1000/3637$ and all sufficiently large
$N$, Theorem 1.1 gives

$$
r_3(N)\le N\exp\big(-c_\beta(\log N)^\beta\big)
$$

for some $c_\beta>0$. For every nonempty such set $E$ and every
fixed $0<\omega<1/4$, the estimate in density form is

$$
\log N\ll_\omega (3+\log(N/|E|))^{3.637+\omega}.
$$

The denominator decreases by $0.020$ from the
[projected sums paper](https://github.com/ZachL111/erdos-142/tree/9b10397d1bfdf0bd568a92469cd207141466289d/projected-sums).
In particular this range includes $1000/3657$. The endpoint
$1000/3637$, an effective crossover and the asymptotic equivalent
asked for in [Erdős problem 142](https://www.erdosproblems.com/142)
remain open.

## Proof guide

A frequency has a chosen representation by a word. One wants to
learn how many independent choices remain when some of its letters
have been observed. The proof uses the same distribution on words for
five estimates.

* [The common law](setting.tex) and [the first two tests](shared.tex)
  specify the lengths, observation scales and support bounds inherited
  from the earlier papers.
* [Section 3](erasure.tex) works on the squared amplitudes. It estimates
  how much one can recover about a letter from samples of earlier lists.
* [Section 4](power.tex) records a multiset of indices after taking a
  power of the entire sum. Its coefficient of the entropy surplus may
  be negative, so the last calculation retains the sign.
* [Section 5](offers.tex) states the weighted estimate. Sections 6 to 9
  [optimize the product](density.tex), [compare the histories](histories.tex),
  [count signed returns](shuffle.tex) and
  [remove the observations](reversal.tex) in reverse order. The density
  factor survives each step, including the replacement of an empirical
  average by a sum over the original alphabet.
* [Section 10](assembly.tex) combines the estimates, eliminates the
  predictor variable and verifies a strict margin by subdivision of
  closed triangles. The last section also explains the parameter order.

## Reproduce the checks

Run these commands from this directory with Python 3.10 or newer
and the pinned Lean 4.33.1 toolchain.

```sh
python3 -I -B verify.py
sh lean/check.sh
shasum -a 256 -c SHA256SUMS
```

The [cuts](cuts.tsv) and [weights](weights.tsv) are exact decimals.
The [verifier](verify.py) checks the parameters, global coefficients,
the separate last case and a margin above $1/8000$ in each of the six
mixed cases. It divides by size after subtracting the margin and
checks the entire closed region, including the boundary at infinite
size. The [recorded run](verification.txt) has 17,187 terminal triangles.

The [Lean supplement](lean/README.md) checks the finite table
conditions and proves the algebraic rules used for the comparison.
Python checks the particular subdivision. The analytic proof and
the translation of its formulas into the verifier require mathematical
review. Theorem 1.1 has no full Lean formalization here.

To rebuild the PDF, run the following command three times with
pdfLaTeX and the packages listed in [main.tex](main.tex).

```sh
pdflatex -no-shell-escape -halt-on-error -jobname=recorded-products main.tex
```

## Authorship and review

Zachary J. Lewis is the sole human author. Codex (OpenAI) assisted
with the arguments, writing, computations and checks. A separate
model-assisted review examined the analytic proof and reconstructed
the comparisons. The paper credits earlier contributions to the
series. This preprint has had no independent human peer review.
