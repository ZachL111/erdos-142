# Multiscale restriction for three-term arithmetic progressions

**Zachary J. Lewis** · Independent researcher

[zachthinksmedia@gmail.com](mailto:zachthinksmedia@gmail.com) · December 2026

[Paper](multiscale-restriction.pdf) · [LaTeX source](main.tex) · [Witness](witness.csv) · [Exact verifier](verify.py) · [Lean checks](lean/README.md)

## Result

Let $r_3(N)$ be the maximum size of a subset of the first $N$ positive
integers with no nonconstant three-term arithmetic progression.
Theorem 1.1 gives, for every fixed $0<\beta<1/3.7227$ and all sufficiently
large $N$,

$$
r_3(N)\le N\exp\left(-c_\beta(\log N)^\beta\right)
$$

for some $c_\beta>0$. For a nonempty progression-free set $E$ of density
$|E|/N$, the underlying estimate is

$$
\log N\ll_\omega \left(3+\log(N/|E|)\right)^{3.7227+\omega}
\qquad(0<\omega<1/4).
$$

The endpoint $\beta=1/3.7227$ and the asymptotic formula in Erdős
problem 142 remain open. This paper concerns three terms only.

| Method | Rank parameter exponent $A_0$ | Integer exponent range |
|---|---:|---:|
| [Replica-permutation shuffling](../replica-permutation/) | 1.7338 | $\beta<1/3.7338$ |
| [Higher-arity interpolation](../higher-arity-interpolation/) | 1.73183 | $\beta<1/3.73183$ |
| Multiscale restriction | 1.7227 | $\beta<1/3.7227$ |

## Proof guide

The proof uses the physical and contact results of the
[replica-permutation paper at commit 29393e1f42d1](https://github.com/ZachL111/erdos-142/tree/29393e1f42d1cdb228e50ca50c3a28eb05492c03/replica-permutation)
and the low-word interpolation argument of the
[higher-arity paper at commit b5f5c20170e9](https://github.com/ZachL111/erdos-142/tree/b5f5c20170e9bc4349da66511e1798d161225dd7/higher-arity-interpolation).

- **Section 2** gives a criterion for a finite collection of sampling experiments. Each slot has a label recording the first scale at which its symbol is classified as low.
- **Section 3** bounds a tensor on random subsets of its coordinate lists. The proof uses a matrix estimate for sampling without replacement and controls powers of the tensor polynomial.
- **Sections 4–5** construct nested lists on one tuple law. A high slot may admit a longer list than is needed for insertions. A uniform subset of ranks is retained, and a target can be inserted only there. The information estimate uses the retained size.
- **Sections 6–7** use unordered covers on the original law and at the one-word endpoint of interpolation. The weighted moment at the shorter scale combines with the restricted tensor estimate to give the price bound.
- **Sections 8–9** verify the parameters and pass through the bounded and growing multiplicity regimes to the integer result.

## Exact certificate

The [100 rows](witness.csv) also appear in the paper's appendix.
Each gives a scale, a pivot flag and two probability numerators with
denominator $10^{10}$. Flag zero selects $B_{\min}$ and flag one selects
$3A_0/2$. Positive numerators give 97 single-slot and 94 blended
experiments. All the blends have $\Lambda=\Gamma=1$ exactly.

For each of the 101 possible labels, the weighted gain splits into a
function of two geometric variables and a function of predictability.
The first minimum is taken over six vertices and the second over a
continuous piecewise affine function. The verifier checks both
unbounded tails. The least surplus over $2t/(3-c)$ occurs at label 57
and is at least $0.000018243173$, exceeding the required $0.00001$.

From this directory use Python 3.9 or later with the standard library.

~~~
python3 -I -B verify.py
~~~

The [recorded output](verification.txt) includes the contact margins,
five rejected input changes and a test with an interior minimum.
The separate Lean 4.33.1 checks require no Mathlib installation.

~~~
sh lean/check.sh
~~~

See the [Lean scope and mapping](lean/README.md) and the
[recorded output](lean/check-output.txt). To rebuild the PDF with
Latin Modern fonts, run

~~~
pdflatex -no-shell-escape -halt-on-error main.tex
pdflatex -no-shell-escape -halt-on-error main.tex
~~~

The distributed file is [multiscale-restriction.pdf](multiscale-restriction.pdf).
Build metadata may vary. File hashes are listed in [SHA256SUMS](SHA256SUMS).

## Status and disclosure

This is an unrefereed preprint without independent human peer review.
Lean covers selected algebraic and rational claims. The analytic
estimates, the reduction to finite tests and the integer theorem
depend on the written proofs.

Zachary J. Lewis is the sole human author. AI research assistance included
GPT-6.3 Astra and Codex (OpenAI), Gemini 4 Neon (Google) and Claude
Fable 5.2 (Anthropic). Contributions across this work and its predecessors
included the underlying method, the multiscale argument, numerical
certificates, manuscript preparation and model-assisted checks.
