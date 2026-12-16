# Higher-k progression-free lower bounds via matched-knot linear tests, binary-tree decompositions, Howell reductions, and mod-17 factorization

**Zachary J. Lewis** · Independent researcher

[zachthinksmedia@gmail.com](mailto:zachthinksmedia@gmail.com) · December 2026

[Read the paper](higher-k-lifts.pdf) · [LaTeX source](main.tex) · [Exact verifier](verify.py) · [Witness data](witness_data.py) · [Lean checks](lean/README.md)

## Result

For $k \ge 3$, let $r_k(N)$ denote the maximum cardinality of a subset of
$\{1, \dots, N\}$ containing no nontrivial $k$-term arithmetic progression, and
write $n = \lceil \log_2 k \rceil$. In Rankin's iterative lifting framework,
admissible stage densities $\rho_{2^j} \in (0, 1)$ ($0 \le j \le n - 2$) and
terminal exponent $\gamma$ yield

$$
r_k(N) \ge N \cdot 2^{-(C_k + o(1))(\log_2 N)^{1/n}},
\qquad
C_k = n \left(2^{n-1}\gamma \prod_{j=0}^{n-2} \log_2\!\left(\frac{1}{\rho_{2^j}}\right)\right)^{1/n}.
$$

This paper establishes **20 new certified lower-bound exponent records** across
$k = 12$ and $k = 14, \dots, 32$, including all 16 Tier-5 lengths
$k = 17, \dots, 32$, beating Alexander S. Donahue's 16 December 2026
`erdos-142-cyclotomic-spectral-cascade` records at every one of those 20
lengths by up to `1.127589` units. In particular:

- **Tier 4 ($n = 4$, O'Bryant $11.313708$):** $C_{12} < 7.406237$,
  $C_{14} < 6.036812$, $C_{15} < 5.594619$, and $C_{16} < 5.334066$ ($52.85\%$
  below O'Bryant).
- **Tier 5 ($n = 5$, O'Bryant $20.000000$):** all 16 lengths
  $k = 17, \dots, 32$ strictly improve the prior records, reaching
  $C_{26} < 9.643014$, $C_{31} < 9.292149$ (`-1.127589` vs. `10.419738`), and
  $C_{32} < 9.098392$ ($54.51\%$ below O'Bryant).

Erdős Problem 142 remains open.

## Comparison with prior records (20 new certified records)

Every prior value below is from Donahue's 16 December 2026
`erdos-142-cyclotomic-spectral-cascade` repository. Boldface rational inputs
mark stage densities or terminal exponents newly established in this paper.

| $k$ | $n$ | $\rho_1$ | $\rho_2$ | $\rho_4$ | $\rho_8$ | $\gamma$ | Prior $C_k$ | **Certified $C_k$** | Delta | vs. O'Bryant |
|---:|---:|---|---|---|---|---|---:|---:|---:|---:|
| **12** | 4 | $4/5$ | **$247/700$** | $34217/475200$ | -- | $4/5$ | `7.414505` | **`7.406237`** | `-0.008268` | $-34.54\%$ |
| **14** | 4 | $5/6$ | **$2059/4800$** | **$4657/38000$** | -- | $2/3$ | `6.110737` | **`6.036812`** | `-0.073925` | $-46.64\%$ |
| **15** | 4 | $17/20$ | **$18911/43200$** | **$1191/9500$** | -- | $4/7$ | `5.661571` | **`5.594619`** | `-0.066952` | $-50.55\%$ |
| **16** | 4 | **$6/7$** | **$18911/43200$** | **$27658/218625$** | -- | $1/2$ | `5.469280` | **`5.334066`** | `-0.135214` | $-52.85\%$ |
| **17** | 5 | **$6/7$** | **$18911/43200$** | **$444277/3498000$** | $1/256$ | $1$ | `12.809294` | **`12.584409`** | `-0.224885` | $-37.08\%$ |
| **18** | 5 | **$6/7$** | **$347/770$** | **$131/1000$** | $1/256$ | $1$ | `12.780491` | **`12.456994`** | `-0.323497` | $-37.72\%$ |
| **19** | 5 | **$6/7$** | **$18317/40320$** | **$101/750$** | $1/256$ | $8/9$ | `12.450038` | **`12.109147`** | `-0.340891` | $-39.45\%$ |
| **20** | 5 | **$6/7$** | **$884/1925$** | **$821/6000$** | $1/256$ | $8/9$ | `12.416064` | **`12.056545`** | `-0.359519` | $-39.72\%$ |
| **21** | 5 | **$6/7$** | **$448/975$** | **$209/1500$** | $1/256$ | $4/5$ | `12.142960` | **`11.781818`** | `-0.361142` | $-41.09\%$ |
| **22** | 5 | **$7/8$** | **$448/975$** | **$209/1500$** | $1/256$ | $4/5$ | `12.142403` | **`11.448271`** | `-0.694132` | $-42.76\%$ |
| **23** | 5 | **$7/8$** | **$97/210$** | **$209/1500$** | **$4077/1024000$** | $8/11$ | `11.904405` | **`11.209186`** | `-0.695219` | $-43.95\%$ |
| **24** | 5 | **$7/8$** | **$157/330$** | $25/144$ | **$8777/2048000$** | $8/11$ | `11.506644` | **`10.832848`** | `-0.673796` | $-45.84\%$ |
| **25** | 5 | **$7/8$** | **$257/540$** | $25/144$ | **$4389/1024000$** | **$2/3$** | `11.344053` | **`10.644904`** | `-0.699149` | $-46.78\%$ |
| **26** | 5 | **$8/9$** | **$1/2$** | $1/5$ | $1/81$ | $2/3$ | `10.419738` | **`9.643014`** | `-0.776724` | $-51.78\%$ |
| **27** | 5 | **$8/9$** | **$1/2$** | $1/5$ | $1/81$ | **$8/13$** | `10.419738` | **`9.489872`** | `-0.929866` | $-52.55\%$ |
| **28** | 5 | **$8/9$** | **$1/2$** | $1/5$ | $1/81$ | **$8/13$** | `10.419738` | **`9.489872`** | `-0.929866` | $-52.55\%$ |
| **29** | 5 | **$8/9$** | **$1/2$** | $1/5$ | **$9402601/759375000$** | **$4/7$** | `10.419738` | **`9.349003`** | `-1.070735` | $-53.25\%$ |
| **30** | 5 | **$8/9$** | **$1/2$** | $1/5$ | **$601771/48600000$** | **$4/7$** | `10.419738` | **`9.349000`** | `-1.070738` | $-53.25\%$ |
| **31** | 5 | **$8/9$** | **$1/2$** | $1/5$ | **$3039721/243000000$** | **$5/9$** | `10.419738` | **`9.292149`** | `-1.127589` | $-53.54\%$ |
| **32** | 5 | **$8/9$** | **$1/2$** | $1/5$ | **$3039721/243000000$** | $1/2$ | `9.837145` | **`9.098392`** | `-0.738753` | $-54.51\%$ |

The remaining 8 lengths across $k = 5, \dots, 32$ ($k = 5, \dots, 11$ and
$k = 13$) are also certified from first principles in `verify.py` and listed in
Tables 1 and 2 of the paper. At $k = 11$, our rational inputs are identical to
Donahue's (`7.472658`), and our tighter 24-term `atanh` ceiling yields
`7.472657`; accordingly $k = 11$ is classified as baseline and is not counted
among the 20 new records.

## Reading the argument

1. **Section 1.** States Theorem 1.1, records the full 28-row master comparison
   table and exact rational stage inputs for $k = 5, \dots, 32$, and outlines
   the five mechanisms driving the 20 new records.
2. **Section 2.** Proves Theorem 2.1 (exact affine matched-knot
   quadratic-augmented linear tests with $\theta = 1$, zero convexity gap,
   column binning, and lifting with modulus $M_r$), certifying $\rho_1 = 6/7$
   at $k = 16$, $7/8$ at $k = 22$, and $8/9$ at $k = 26$.
3. **Section 3.** Proves Theorem 3.1 (the 79-node exact integer binary-tree
   decomposition of Stage-2 circle quadratics on $[0, 1/2)$ at $k = 14$, giving
   direct admissibility of $\rho_2 = 1/2$ for $k \ge 26$) and Theorem 3.2 (the
   general two-sided unequal-interval lift criterion in Regimes A and B with
   alphabet trimming and sum-of-squares width $d^{-3D}$), together with the
   self-contained $k = 8$ period-4 exclusion and all two-sided Stage-2 lifts at
   $k = 12$ and $k = 14, \dots, 25$.
4. **Section 4.** Proves Theorem 4.1 (self-contained $k = 9$ peeling at $1/9$,
   27- and 29-node binary trees for $Q_4 = \Phi_2 \Phi_3 \Delta^4$ at $k = 14$
   and $k = 15$, and monotone mixed-$(u_2 + u_3)$ exclusions) and Proposition
   4.2 (two-sided $m = 3$ lifts in `pure_d5` mode for $k = 14, \dots, 17$ and
   `mod_u2` mode via $\Phi_2 \Delta^5$ for $k = 18, \dots, 21$, inherited by
   $k = 22, 23$).
5. **Section 5.** Proves Theorem 5.1 (Stage-4 peeling at $1/81$ and $1/57$,
   higher-$u_3$ exclusion via 6 exact $\Phi_2 \Delta^9$ duals, and monotone
   mixed caps), Theorem 5.2 (exact Howell normal form modular reductions over
   $\mathbb{Z}/16\mathbb{Z}$ and $\mathbb{Z}/27\mathbb{Z}$), and Proposition
   5.3 (breaking both Donahue octic barriers $1/256$ at $k = 23, 24, 25$ and
   $1/81$ at $k = 29, 30, 31, 32$ using alternating zero-on-third-residue
   duals).
6. **Section 6.** Proves Theorem 6.1 (mod-17 connected-component factorization
   giving $c \ge r - t$ 17-symmetric component unions) and Corollary 6.2
   (automated 100% shape-and-component coverage across all 13 violating
   $(k, t, r)$ triples, including closing $(23, 1, 5)$, paired with
   degenerate-key-guarded $\mathbb{F}_{1000003}$ rank elimination).
7. **Section 7.** Completes the proof of Theorem 1.1 and documents the
   zero-float Python verifier, all 10 adversarial negative controls, the 24
   standalone Lean 4.33.1 declarations, and the verification scope and
   disclosure.

## Reproduction

### Rebuild the PDF

Use either Tectonic or a standard pdfLaTeX installation with Latin Modern
fonts. The LaTeX source is pure ASCII, embeds the bibliography, and requires no
shell escape or external figures.

```sh
pdflatex -no-shell-escape -halt-on-error main.tex
pdflatex -no-shell-escape -halt-on-error main.tex
```

or

```sh
tectonic main.tex
```

The distributed PDF has the descriptive filename `higher-k-lifts.pdf`. PDF
metadata can vary between builds.

### Reproduce the exact rational checks

Run the following with Python 3.9 or later (standard library only, zero
external packages, zero floating-point literals, zero `float()` calls, and zero
`int/int` divisions anywhere in the certification path; assertions enabled, no
`-O`):

```sh
python3 -I -B verify.py
```

This verifies all five stages from first principles using `witness_data.py`,
certifies all 28 rows of the master table ($k = 5, \dots, 32$) with strict
exact-ceiling arithmetic, and confirms that all 10 adversarial negative
controls raise `AssertionError`. Expected output (aside from wall-clock elapsed
seconds) is recorded in [verification.txt](verification.txt).

### Reproduce the selected Lean 4 checks

Run the following with Lean 4.33.1 available (no Mathlib checkout required):

```sh
sh lean/check.sh
```

[Verification notes](lean/README.md) map the manuscript to all 24 formal
declarations in `lean/HigherKLifts.lean` (zero `Classical.choice` across the
entire file). [Recorded output](lean/check-output.txt) includes the toolchain
version and full axiom reports. File hashes for this copy are in
[SHA256SUMS](SHA256SUMS).

## Status and disclosure

This is an unrefereed preprint and has not undergone human peer review. The
written proof has undergone model-assisted adversarial audit. Human peer review
and an end-to-end Lean 4 formalization of Theorem 1.1 remain outstanding.

Scope of each verification layer:

- `verify.py` (with `witness_data.py`) certifies in exact zero-float Python
  arithmetic all Stage-1 matched-knot arrangement vertices, the 79-node Stage-2
  binary tree and 27/29-node Stage-3 $Q_4$ trees, all peeling, higher-$u_3$,
  and mixed duals, all two-sided unequal-interval word tables, all 1,048,576
  ($m = 16$) and 177,147 ($m = 27$) Stage-4 Howell words, automated Stage-5
  shape-and-component coverage and $\mathbb{F}_{1000003}$ rank exclusions, all
  28 master-table rows, and 10/10 adversarial negative controls.
- Lean 4.33.1 (`lean/HigherKLifts.lean`) machine-checks 24 declarations with
  zero `Classical.choice` (9 zero-axiom `decide` theorems, 5 `[propext]`
  theorems, and 10 `[propext, Quot.sound]` theorems): Stage-1 exact quadratic
  cancellation at $\theta = 1$, position-symmetry first-moment vanishing, and
  column-binning energy bound; two-sided dual contradiction, monotone mixed
  linearity, exact operator half-$L^1$ norms, Fine-Wilf overlap, and lifting
  thresholds; Stage-4 $|m_2| \le 1$ exclusion on $[0, 1/128)$, pivot
  divisibility-order reduction, and all 4 Howell invariants over
  $\mathbb{Z}/16\mathbb{Z}$ and $\mathbb{Z}/27\mathbb{Z}$; Stage-5 mod-17
  Frobenius binomials, $(\Delta^{17} v)_i \equiv v_{i+17} - v_i \pmod{17}$,
  connected-component rank bound and 17-symmetry, and all 13 violating
  $(k, t, r)$ triples; plus constructive Rankin monotone transfers and exact
  12-term `atanh` master-table certification of all 20 new records and strict
  improvement over all 20 prior Donahue (16 December 2026) records.
- The written proof (`main.tex` / `higher-k-lifts.pdf`) and cited literature
  establish Rankin's composition theorem, alphabet trimming, column binning,
  sum-of-squares lifting, and the thin-set random construction.

Zachary J. Lewis is the sole human author. The author credits **GPT-6.3 Astra**
(OpenAI), **Claude Fable 5.2** (Anthropic), and **Gemini 4 Neon** (Google) as
AI research assistants. AI tools helped develop the five constructions, search
for integer duals and Howell reductions, run adversarial proof audits, prepare
the manuscript, and write the exact rational and Lean 4 checks.
