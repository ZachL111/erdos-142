# Periodic components in constructions of progression-free sets

**Zachary J. Lewis** · Independent researcher · December 2026

[zachthinksmedia@gmail.com](mailto:zachthinksmedia@gmail.com)

[Paper](periodic-lifts.pdf) · [LaTeX](main.tex) · [Comparison](../COMPARISON.md) · [Coefficient calculation](verify.txt)

For fixed $k$ from 5 to 16, let $n=\lceil\log_2 k\rceil$ and $L=\log_2 N$. Table 1 of the paper supplies explicit coefficients for

$$
r_k(N)\ge N\,2^{-(C_k+o(1))L^{1/n}}.
$$

## What changes

A polynomial sequence on the circle may wrap around as its representatives change. For values confined to a suitable interval, Lemma 4 splits each row into an ordinary polynomial and a periodic sequence. Different rows may have different periods. Lemma 5 separates the polynomial contribution to the sum of squares. This makes the oscillation of each polynomial small enough that a single integer multiplier removes the periodic component and gives an ordinary polynomial in each row.

The general theorem works without computation. For particular lengths, Sections 4 to 6 use different functions for different positions, unequal intervals and finite tests. The last stage uses either a sparse random set or a graph construction. Proposition 11 applies to every even degree at least four.

[Alexander Stephen Donahue’s digit lifts](https://github.com/0thernes/erdos-142-atlas/blob/58561c07aa30982ed1fe9545a3eb8e961358403e/lab/p11_staircase/paper.tex), his [constant-weight construction](https://github.com/0thernes/erdos-142-atlas/blob/58561c07aa30982ed1fe9545a3eb8e961358403e/lab/scale_stability/FiveTerms.tex) and [Jesse Candido’s modular lifts](https://doi.org/10.5281/zenodo.24666488) are among the antecedents. See the bibliography and the [five-term paper](../five-terms/five-terms.pdf) for context.

## Reproduce the calculations

Run the following in this directory with Python 3.9 or later and no optimization flag. No network access, solver, or external Python package is required.

```sh
python3 -B affine.py
python3 -B quadratic.py
python3 -B quartic.py
python3 -B verify.py
```

| Program | Content | Expected output |
|---|---|---|
| [affine.py](affine.py) | All five weight arrays, enumeration of polygonal regions and tests of their vertices | [Counts](affine.txt) |
| [quadratic.py](quadratic.py) | Rational upper limits and all 2,187 cases per length at lengths 9 through 13 | [Exclusions](quadratic.txt) |
| [quartic.py](quartic.py) | Newton interpolation, the 512 distinct candidate words per length and signed divided-difference tests | [Exclusions](quartic.txt) |
| [verify.py](verify.py) | Partition ranks, 1,365 distinct primitive columns at length 15, and evaluation of Table 1 | [Results](verify.txt) |

All discrete assertions are checked with exact arithmetic. The final decimals in the coefficient output are for display. The [collection-wide calculation](../coefficients.py) independently evaluates the displayed rational inputs at higher precision. The scripts cover the finite checks named in the text. The reduction to these checks and all infinite arguments rely on the paper.

To rebuild, run `pdflatex -no-shell-escape -halt-on-error main.tex` three times. The bibliography is embedded.

The author credits GPT-6.3 Astra (OpenAI) and Claude Fable 5.2 (Anthropic) as AI research assistants. The arguments have received model-assisted checks. Expert review remains open.
