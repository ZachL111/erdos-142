# Projected sums and three-term progressions

**Zachary J. Lewis** · Independent researcher · December 2026

[Paper](projected-sums.pdf) · [LaTeX](main.tex) · [Exact verifier](verify.py) · [Lean supplement](lean/README.md) · [Checksums](SHA256SUMS)

## The bound

Let $r_3(N)$ be the largest size of a subset of $\{1,\ldots,N\}$
with no nonconstant three-term arithmetic progression.
For every fixed $0<\beta<1000/3657$ and all sufficiently large
$N$, Theorem 1.1 gives

$$
r_3(N)\le N\exp\big(-c_\beta(\log N)^\beta\big)
$$

for some $c_\beta>0$. For every nonempty such set $E$ and every
fixed $0<\omega<1/4$, the estimate in density form is

$$
\log N\ll_\omega (3+\log(N/|E|))^{3.657+\omega}.
$$

The exponent denominator decreases by $0.045$ from the
[Shorter lists paper](https://github.com/ZachL111/erdos-142/tree/1a3a117440269d49b982b725743dd2853c115543/shortened-transport).
In particular the previous threshold $500/1851$ is in the proved
range. The argument leaves the endpoint $1000/3657$, an effective
crossover and the asymptotic equivalent in
[Erdős problem 142](https://www.erdosproblems.com/142) open.

## Where the improvement comes from

A frequency is represented by a word, with one letter chosen from
each of several lists. A short description of the sum of many
independent frequencies costs at most the sum of the description
lengths of the histograms in those lists. The argument forces this
bound to be nearly attained even after moving to the actual
frequencies used for the estimates.

* [Selection](selection.tex) and [projection](projection.tex)
  show how to keep a bound on sums after restricting to a subset
  of the positions and changing the word law. Different words
  can have the same sum.
* [Records](records.tex) and [the common classification](common.tex)
  prepare one law for four tests. These estimates use a common
  ordering, so their conditional entropy deficits can be combined.
* [Columns](columns.tex) give one test. [Return estimates](products.tex)
  on projected words make possible a second test by
  [successive products](supported.tex). The third uses an
  [empirical measure](empirical.tex) and
  [weighted counts](charges.tex) to remove sampled entries.
  The fourth [erases a block](prices.tex) of letters while retaining
  its squared Fourier energy.
* [Section 12](comparison.tex) combines the estimates. It includes
  an elementary last case and a finite rational comparison that
  covers the unbounded size range in the other eight cases.

## Reproduce the checks

Run these commands from this directory with Python 3.10 or newer
and the pinned Lean 4.33.1 toolchain.

```sh
python3 -I -B verify.py
sh lean/check.sh
shasum -a 256 -c SHA256SUMS
```

The verifier reads the [cuts](cuts.tsv) and [weights](weights.tsv)
as exact rationals. It checks the parameters, the global coefficients
and a strict surplus above $1/4000$ for finite size on each of the
eight continuous domains. After subtracting $1/4000$ and dividing
by size, it checks strict positivity also on the face at infinity.
See [verification.txt](verification.txt) for the recorded run.
The [Lean supplement](lean/README.md) checks the finite table
conditions and proves general lower-bound rules. The individual
subdivisions run in Python. The analytic proof and the translation
of its formulas into the verifier remain matters for review.
The interval theorem has no full Lean formalization here.

To rebuild the PDF, run the following command three times with
pdfLaTeX and the packages listed in [main.tex](main.tex).

```sh
pdflatex -no-shell-escape -halt-on-error -jobname=projected-sums main.tex
```

## Authorship and review

Zachary J. Lewis is the sole human author. Codex (OpenAI) assisted
with the arguments, writing, computations and checks. A separate
model-assisted review examined the analytic proof and reconstructed
the comparisons. The paper credits earlier contributions to the
series. This preprint has had no independent human peer review.
