# Pre-marked sigma-asymmetric torus towers for Behrend's constant

**Zachary J. Lewis** · Independent researcher

[zachthinksmedia@gmail.com](mailto:zachthinksmedia@gmail.com) · December 2026

[Read the paper](premarked-tower.pdf) · [LaTeX source](main.tex) · [Exact verifier](verify.py) · [Lean checks](lean/README.md)

## Result

Let $r_3(N)$ be the maximum cardinality of a subset of $\{1, \dots, N\}$
containing no three distinct integers in arithmetic progression, and let
$C_{4c}$ and $C_{\mathrm{nat}} = C_{4c}\sqrt{\ln 2}$ denote the binary- and
natural-logarithm Behrend exponent constants defined by

$$
r_3(N) \ge N \cdot 2^{-(C_{4c} + o(1))\sqrt{\log_2 N}}
= N \exp\left(-(C_{\mathrm{nat}} + o(1))\sqrt{\ln N}\right).
$$

This paper constructs an explicit recursive torus tower with certified volume
growth rate $\lambda = 580{,}518{,}489 / 10^9 = 0.580518489$, establishing

$$
C_{4c} \le \sqrt{8\log_2(1/\lambda)} < 2.505332039479 < 2.505332040,
$$

$$
C_{\mathrm{nat}} \le \sqrt{8\ln(1/\lambda)} < 2.085825741950 < 2.085825742.
$$

Relative to Donahue v3 ($\lambda = 0.580518449$, $C_{4c} < 2.505332199$), this
improves $\lambda$ by $\Delta\lambda = +4.00 \times 10^{-8}$, improves $C_{4c}$
by $\Delta C_{4c} = -1.587 \times 10^{-7}$ (12-decimal: $2.505332198192$ down to
$2.505332039479$), improves $C_{\mathrm{nat}}$ by
$\Delta C_{\mathrm{nat}} = -1.321 \times 10^{-7}$, and clears Donahue v3's 2D
$(x, h)$ continuum eigenvalue ceiling ($\approx 0.5805184508$) by
$+3.82 \times 10^{-8}$. Erdős Problem 142 remains open.

## Comparison with prior bounds

| Construction | Certified $\lambda$ | Certified $C_{4c}$ | Certified $C_{\mathrm{nat}}$ |
|---|---:|---:|---:|
| Behrend (1946) | -- | $2\sqrt{2} \approx 2.82843$ | $2.35482$ |
| Elsholtz-Hunter-Proske-Sauermann (2024) | -- | $2.66654$ | $2.22004$ |
| Elsholtz-Roth (Nov 2026) | -- | $2.60685$ | $2.17035$ |
| Bendkule $K=5$ (Dec 13, 2026) | $0.560302979$ | $2.585685104$ | $2.152724056$ |
| Lewis signed-displacement tower (Dec 14, 2026) | $0.580517000$ | $2.505337948$ | $2.085830749$ |
| Gu row-memory tower (PR #840, Dec 15, 2026) | $0.580518040$ | $2.505333822$ | $2.085827314$ |
| Donahue PR #860 (Dec 15, 2026) | $0.580518344$ | $2.505332615$ | $2.085826309$ |
| Kawane sigma-asymmetric tower (PR #865, Dec 15, 2026) | $0.580518375$ | $2.505332492$ | $2.085826118$ |
| Donahue signed 1-sided memory (PR #932, Dec 16, 2026) | $0.580518412$ | $2.505332346$ | $2.085825997$ |
| Donahue v3 nonzero marked memory (Dec 16, 2026) | $0.580518449$ | $2.505332199$ | $2.085825875$ |
| Donahue v3 2D $(x, h)$ continuum ceiling | $\approx 0.5805184508$ | $\approx 2.505332191$ | $\approx 2.085825868$ |
| **This work (Pre-marked tower, $K = 18$)** | **$0.580518489$** | **$< 2.505332040$** | **$< 2.085825742$** |

## Reading the argument

1. **Section 1.** States Theorem 1.1, compares prior Entry 4c records, and explains why activating sigma-asymmetric slope reduction only for $z_{\mathrm{eff}} > 1/2$ saturates at the 2D continuum ceiling while pre-marking across $z_{\mathrm{eff}} \in [z_1, 1/2]$ breaks through it.
2. **Section 2.** Specifies all exact rational parameters at $n = 73{,}728$ with $K = 18$ pre-marked tiers partitioning $[30{,}690/73{,}728,\ 31{,}050/73{,}728]$, defines the three mutually exclusive state types and recursive torus sets $K_d(s)$, and records exact domain preservation and representative containment $w \in (-1/10, 9/10)$.
3. **Section 3.** Proves generalized triple-sum exclusion across arbitrary heterogeneous mixtures of unmarked, pre-marked, and marked states (Lemma 3.1), Carry $-1$ elimination (Lemma 3.2), and compact trimming with a quantitative quadratic height function (Lemma 3.3).
4. **Section 4.** Defines the positive volume operator and the non-circular two-stage test function $f$, reduces $\mathcal{R} f \ge \lambda f$ to three one-dimensional inequalities, proves the quadratic concave slope envelope and signed linear-density chi bounds (Proposition 4.1), strict concavity of all 18 pre-marked profiles $G_k$ (Proposition 4.2), and the two-region chord allowance and marked concavity (Proposition 4.3), yielding $|K_d(0, 0, +1, 0, 0)| \ge \frac{1}{10}\lambda^{d-1}$.
5. **Section 5.** Transfers the torus bound to three-term progression-free subsets of $\{1, \dots, N\}$ via random affine maps modulo an odd base $Q > N^{1/h}$ and converts $\lambda$ to $C_{4c}$ and $C_{\mathrm{nat}}$ using the exact 24-term $\operatorname{atanh}$ series.
6. **Section 6.** Summarizes the exact rational certification, independent uncached replay, 11/11 negative controls, finite-depth sanity tests, and Lean 4.33.1 checks.

## Reproduction

### Rebuild the PDF

Use either Tectonic or a standard pdfLaTeX installation with Latin Modern fonts.
The LaTeX source is pure ASCII, embeds the bibliography, and requires no shell
escape or external figures.

```sh
pdflatex -no-shell-escape -halt-on-error main.tex
pdflatex -no-shell-escape -halt-on-error main.tex
```

or

```sh
tectonic main.tex
```

The distributed PDF has the descriptive filename `premarked-tower.pdf`. PDF
metadata can vary between builds.

### Reproduce the exact rational checks

Run the following with Python 3.9 or later (standard library only, zero external
packages, zero floating-point arithmetic in the certification path).

```sh
python3 -I -B verify.py --controls --sanity
```

This runs the 100-turn exact fixed-point certifier at $n = 73{,}728$ (including
independent uncached direct replay of all 19 marked knots and all 54 pre-marked
knots), rejects all 11 adversarial negative controls, and executes the
exact-rational finite-depth 3-AP-freeness sanity tests across $d = 1, 2, 3, 4$.
Expected output (aside from wall-clock elapsed seconds) is recorded in
[verification.txt](verification.txt).

### Reproduce the selected Lean 4 checks

Run the following with Lean 4.33.1 available (no Mathlib checkout required).

```sh
sh lean/check.sh
```

[Verification notes](lean/README.md) map the manuscript to the 21 formal
declarations across `PreMarkedGeometry.lean` and `ExactLogBounds.lean`.
[Recorded output](lean/check-output.txt) includes the toolchain version and
axiom reports. File hashes for this copy are in [SHA256SUMS](SHA256SUMS).

## Status and disclosure

This is an unrefereed preprint and has not undergone human peer review. The
written proof has undergone model-assisted adversarial review. Human peer review
and a complete Lean 4 formalization of Theorem 1.1 remain outstanding.

Scope of each verification layer:

- `verify.py` certifies in exact `fractions.Fraction` arithmetic the 67,555-node
  fixed-point operator inequality, all 19 marked and 54 pre-marked knot
  integrals (verified by independent uncached direct replay), all geometry and
  concavity checks, the quadratic concave slope envelope, the continuum
  `S`-proxy residual, the signed linear-density chi bounds, the 24-term `atanh`
  logarithm conversion, 11/11 adversarial negative controls, and exact-rational
  finite-depth 3-AP-freeness sanity tests for $d = 1, 2, 3, 4$.
- Lean 4.33.1 (`lean/`) machine-checks the pre-marked and marked surplus
  identities, Case 1 cancellation, Carry $-1$ conservation, memory-reset
  invariance, Case 2 strict positivity, heterogeneous `(H3)` assembly, unified
  `(H2)` memory safety, all 18 pre-marked tier geometry and memory inequalities,
  marked and selector geometry, all four two-region chord inequalities, and the
  exact 24-term `atanh` logarithm bounds and 12-decimal sharpness bounds (with
  zero `Classical.choice` in `ExactLogBounds.lean`).
- The written proof (`main.tex` / `premarked-tower.pdf`) establishes the
  continuous Fubini and Lebesgue operator reduction, compact trimming (Lemma
  3.3), and the random affine map transfer from $\mathbb{T}^d$ to integer sets
  (Section 5).

Zachary J. Lewis is the sole author. The author credits **GPT-6.3 Astra**
(OpenAI), **Claude Fable 5.2** (Anthropic), and **Gemini 4 Neon** (Google) as AI
research assistants. AI tools helped develop the pre-marked tower construction,
run adversarial proof audits, prepare the manuscript, and write the exact
rational and Lean 4 checks.
