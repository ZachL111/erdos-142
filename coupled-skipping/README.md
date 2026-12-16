# Multi-slot shuffling, coupled skipping, and an improved bound for three-term arithmetic progressions

**Zachary J. Lewis** · Independent researcher

[zachthinksmedia@gmail.com](mailto:zachthinksmedia@gmail.com) · December 2026

[Read the paper](coupled-skipping.pdf) · [LaTeX source](main.tex) · [Exact verifier](verify.py) · [Lean checks](lean/README.md)

## Result

Let $r_3(N)$ be the largest size of a subset of the first $N$ positive integers
that contains no nonconstant three-term arithmetic progression. The paper gives
a self-contained proof of the following estimate for each fixed
$0<\epsilon<1/3.7351$ and all $N\ge N_\epsilon$, with $c_\epsilon>0$.

$$
r_3(N) \le N \exp\left(-c_\epsilon(\log N)^{1/3.7351-\epsilon}\right).
$$

Note that $1/3.7351 \approx 0.2677304 > 1/4$. The constants depend on $\epsilon$.
The proof leaves the endpoint $1/3.7351$ open. It gives an upper bound for three
terms only, and it does not establish an asymptotic formula for $r_3(N)$.

A companion high-margin parameter tuple in Section 6 gives every exponent below
$1/3.7352$ with minimum rational margin exceeding $10^{-4}$ across all high,
skipping, and low objective checks.
As an independent physical result (Theorem 6.2, Section 6), the same multi-slot
shuffling mechanism with zero histogram weight also establishes the exact $12/7$
physical list-price bound at entropy coefficient $2$ for every $A_0 \in (12/7, 2]$.

## Reading the argument

1. **Section 2.** Assembles the five self-contained analytic primitives: high-power localized density increments on regular Bohr sets, finite-group entropy transport and interpolation with separate labels, conditional private-label sum interpolation, angular regular Bohr hosts with local Bessel and long signed sum bounds, and unrestricted frequency projection inequalities.
2. **Section 3.** Maximizes a priced host functional to obtain two nested regular Bohr hosts $D \supseteq J$ at a common translate carrying exact square-optimized densities with a mixed Fourier deficit, and converts this into a weighted cell alphabet with a uniform all-law sum-rate bound $g(1) \le c_0$, one-letter cubic lower bound $g(0) \ge 3z$, and smooth interior contacts.
3. **Section 4.** Excludes the bounded-multiplicity regime ($\kappa = O(1)$, $\nu = 0$) by constructing a single additive table with one common offset and error box, giving a list cover at any smooth exponent $t \in (1, R)$ with price at most $c_0 \kappa + o(\kappa)$.
4. **Section 5.** Handles the growing-multiplicity regime ($\kappa \to \infty$) via minimal symmetric masks of positive normalized size, stabilized lifts, name mergers, addressed second-moment table refreshes, decoupled low-pool redistribution, and count-group interpolation over a finite-field vector space $\mathbb{F}_q^D$, yielding $3\mu z_E + (1-\mu)P^{\mathrm{list}}(v) \le c_0 \kappa + o(\kappa)$ ($\mu = 1 - 1/v$) with zero added physical axes.
5. **Section 6.** Proves the physical list-price lower bound $P^{\mathrm{list}}(t) \ge c \log_L w(E_0) - o(k)$ for all $A \in [1.7351, 2]$, $0 \le \nu \le 0.132452$, $t = 1.132455$, and $c = 1.867548$. Two new ingredients drive the bound: an exact Gibbs posterior decomposition of multi-slot column shuffling paired with zero-rank joint-merge bucket optimization, and a multi-cutoff coupled skipping principle averaging two adaptive-skipping experiments on a single fixed pre-sampling realization.
6. **Section 7.** Combines Sections 2 through 6 with the integer-to-group embedding to contradict both multiplicity regimes and prove Theorem 1.1.

## Reproduction

### Rebuild the PDF

Use either Tectonic or a standard pdfLaTeX installation with Latin Modern fonts.
The LaTeX source is self-contained, embeds the bibliography, and requires no
shell escape or external figures.

```sh
pdflatex -no-shell-escape -halt-on-error main.tex
pdflatex -no-shell-escape -halt-on-error main.tex
```

or

```sh
tectonic main.tex
```

The distributed PDF has the descriptive filename `coupled-skipping.pdf`. PDF
metadata can vary between builds.

### Reproduce the exact rational checks

Run the following with Python 3.9 or later (standard library only, zero external
packages, zero floating-point tolerances). A successful run finishes with **PASS**.

```sh
python3 -B verify.py
```

Expected output is recorded in [verification.txt](verification.txt).

### Reproduce the selected Lean 4 checks

Run the following with Lean 4.33.1 available (no Mathlib checkout required).

```sh
sh lean/check.sh
```

[Verification notes](lean/README.md) map the manuscript to the formal declarations.
[Recorded output](lean/check-output.txt) includes the toolchain version and axiom
reports. File hashes for this copy are in [SHA256SUMS](SHA256SUMS).

## Status and disclosure

This is a research manuscript for review. The written proof has undergone
model-assisted adversarial review. Human peer review and a complete Lean 4
formalization of Theorem 1.1 remain outstanding. The Python verifier certifies all
finite rational parameter margins and exact tiling bounds; the Lean 4 files check
selected algebraic and exact-integer deductions from stated hypotheses.

Zachary J. Lewis is the sole author. The author credits **GPT-6.3 Astra** (OpenAI),
**Claude Fable 5.2** (Anthropic), and **Gemini 4 Neon** (Google) as AI research
assistants. AI tools helped develop the arguments, run adversarial proof audits,
prepare the manuscript, and write the exact rational and Lean 4 checks.
