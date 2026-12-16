# Completing the Tier-4 lower-bound sweep for Erdos Problem #142: unequal-interval lifts, composite mod-45 envelopes, and odd-high quartic Howell reductions

**Zachary J. Lewis** | Independent researcher

[zachthinksmedia@gmail.com](mailto:zachthinksmedia@gmail.com) | December 2026

[Read the paper](tier-four-lifts.pdf) | [LaTeX source](main.tex) | [Exact verifier](verify.py) | [Witness data](witness_data.py) | [Lean checks](lean/README.md)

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

This paper establishes **5 new certified Tier-4 ($n = 4$) lower-bound exponent
records** at $k = 9, 10, 11, 12, 13$:

- **$k = 9$:** $C_9 < 8.362285$ (`-0.167812` vs. Donahue's `8.530097`, $26.09\%$ below O'Bryant's $11.313708$).
- **$k = 10$:** $C_{10} < 7.965585$ (`-0.000003` vs. Donahue's `7.965588`, $29.59\%$ below O'Bryant).
- **$k = 11$:** $C_{11} < 7.464281$ (`-0.008377` vs. Donahue's `7.472658`, $34.02\%$ below O'Bryant).
- **$k = 12$:** $C_{12} < 7.400470$ (`-0.005767` vs. `higher-k-lifts`'s `7.406237` and `-0.014035` vs. Donahue's `7.414505`, $34.59\%$ below O'Bryant).
- **$k = 13$:** $C_{13} < 6.679483$ (`-0.216977` vs. Donahue's `6.896460`, $40.96\%$ below O'Bryant).

Combined with `slope-memory-tower` ($k = 3, 4$), `five-terms` and
`periodic-lifts` ($k = 5..8$), and `higher-k-lifts` ($k = 14..32$), these five
records complete a **30-out-of-30 certified lower-bound sweep across all
lengths $k = 3..32$**.

Erdos Problem #142 remains open.

## Comparison with prior records ($k = 5..13$)

Boldface rational inputs mark stage densities newly established in this paper.
Every certified constant $C_k$ is a provable strict rational upper bound via
the 24-term exact `atanh` series.

| $k$ | $n$ | $\rho_1$ | $\rho_2$ | $\rho_4$ | $\gamma$ | Prior $C_k$ | Prior holder | **Certified $C_k$** | Delta | vs. O'Bryant | Status |
|---:|---:|---|---|---|---|---:|---|---:|---:|---:|---|
| 5 | 3 | $2/3$ | $1/4$ | - | $1$ | `5.017961` | Lewis (`five-terms`) | `5.017961` | `0.000000` | $-16.37\%$ | baseline (held) |
| 6 | 3 | $2/3$ | $1/4$ | - | $1$ | `5.017961` | Lewis (`five-terms`) | `5.017961` | `0.000000` | $-16.37\%$ | baseline (held) |
| 7 | 3 | $3/4$ | $23/90$ | - | $2/3$ | `3.888986` | Lewis (`periodic-lifts`) | `3.888987` | `+0.000001` | $-35.18\%$ | baseline (Note 1) |
| 8 | 3 | $3/4$ | $1/3$ | - | $1/2$ | `3.287255` | Lewis (`periodic-lifts`) | `3.287255` | `0.000000` | $-45.21\%$ | baseline (held) |
| **9** | **4** | **$23/30$** | $367/1080$ | $1/16$ | $1$ | `8.530097` | Donahue archive | **`8.362285`** | **`-0.167812`** | **$-26.09\%$** | **NEW RECORD** |
| **10** | **4** | $4/5$ | $31/90$ | **$3610141/56620800$** | $1$ | `7.965588` | Donahue cascade | **`7.965585`** | **`-0.000003`** | **$-29.59\%$** | **NEW RECORD** |
| **11** | **4** | $4/5$ | $377/1080$ | **$3923/57600$** | $4/5$ | `7.472658` | Donahue cascade | **`7.464281`** | **`-0.008377`** | **$-34.02\%$** | **NEW RECORD** |
| **12** | **4** | **$1441/1800$** | $247/700$ | $34217/475200$ | $4/5$ | `7.406237` | Lewis (`higher-k-lifts`) | **`7.400470`** | **`-0.005767`** | **$-34.59\%$** | **NEW RECORD** |
| **13** | **4** | **$5/6$** | **$12559/34650$** | **$30629/422400$** | $2/3$ | `6.896460` | Donahue archive | **`6.679483`** | **`-0.216977`** | **$-40.96\%$** | **NEW RECORD** |

**Note 1 ($k = 7$):** Rational inputs are identical to `periodic-lifts`, which
displayed the value rounded to the nearest $10^{-6}$ (`3.888986`), whereas
`verify.py` and `lean/TierFourLifts.lean` report the provable strict rational
ceiling `3.888987` (`+1e-6`).

## Reading the argument

1. **Section 1.** States Theorem 1.1, presents the full $k = 5..13$ certified
   comparison and rational input tables, summarizes the five mechanisms, and
   places all 30 certified records across $k = 3..32$ in context (Table 3).
2. **Section 2.** Proves Theorem 2.1 (Stage-1 `m = 2` unequal-interval lift at
   $k = 9$, killing all 32 period-4 mod-2 words to certify $\rho_1 = 23/30$,
   $M = 12$), Theorem 2.2 (Stage-1 `m = 5` period-5 exclusion clipping
   $V \in [10, 14] \cup [22, 26] \cup [34, 38] \cup [46, 50]$ paired with the
   30-bit restricted piecewise-linear certificate `TWELVE` over 70,966 unclipped
   polygons to certify $\rho_1 = 1441/1800$, $M = 60$ at $k = 12$), and
   Theorem 2.3 (matched-knot quadratic-augmented test at $\mathrm{div} = 20$,
   $N = 37$, exact $\theta = 1$, certifying $\rho_1 = 5/6$, $M = 60$ at
   $k = 13$).
3. **Section 3.** Proves Theorem 3.1 (the 62-node exact integer Farkas-dual
   binary-tree decomposition of Stage-2 circle quadratics on $[0, 17/35)$ at
   $k = 13$, leaving 10 pure periodic leaves with unique $p = 5$ orbit
   $u_5 = (1, 0, 2, 2, 0)/5$) and Theorem 3.2 (the one-sided composite
   $m = 45 = 9 \times 5$ CRT envelope lift with pure-integer strict-cone
   functionals $\beta = (2, -1, -1)$ and $\alpha = (0, 2, 0, -1, -1)$,
   Regime B Vandermonde separation, and $d^{-6}$ sum-of-squares lifting at
   $K(2, 2) = 8 \le 13$, certifying $\rho_2 = 12559/34650$, $M = 180$),
   together with self-contained Stage-2 baselines for $k = 7..12$.
4. **Section 4.** Proves Theorem 4.1 (Stage-3 `k = 9` period-3 peeling at
   $1/9$, universal odd-high and even-high $\Delta^5$ sign decomposition, exact
   $\mathbb{Z}/8\mathbb{Z}$ Howell normal form reductions collapsing $8^5$ to
   $8^3 = 512$ words, and linear column-sum binning without trimming),
   certifying odd-high records at $k = 11$ ($3923/57600$) and $k = 13$
   ($30629/422400$), an exact LP vertex at $k = 10$ ($3610141/56620800$), and
   the self-certified $k = 12$ baseline ($34217/475200$).
5. **Section 5.** Documents the exhaustive negative-results audit explaining
   why the Tier-3 records ($k = 5, 6, 7, 8$) held firm across every Stage-1
   and Stage-2 lever, and proves Proposition 5.1 (palindromic obstructions
   $r_{6, 4}(H) = r_{10, 8}(H) = 1$ and zero-violating-shape thin-set
   exponents across $k = 5..13$).
6. **Section 6.** Completes the proof of Theorem 1.1 and documents the
   zero-float AST-audited Python verifier, all 13 message-tagged adversarial
   negative controls, all 27 standalone Lean 4.33.1 declarations, and the
   verification scope and disclosure.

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

The distributed PDF has the descriptive filename `tier-four-lifts.pdf`. PDF
metadata can vary between builds.

### Reproduce the exact rational checks

Run the following with Python 3.9 or later (standard library only, zero
external packages, zero floating-point literals, zero `float()` calls, and zero
`/` (`ast.Div`) operators anywhere in `verify.py` or `witness_data.py`,
enforced by a built-in AST self-audit; assertions enabled, no `-O`):

```sh
python3 -I -B verify.py
```

This verifies all three stages, all baselines, and all terminal exponents from
first principles using `witness_data.py`, certifies all 9 rows of the master
table ($k = 5..13$) with exact 24-term `atanh` ceiling arithmetic, and confirms
that all 13 adversarial negative controls raise `AssertionError` with their
exact target messages. Expected output (aside from wall-clock elapsed seconds)
is recorded in [verification.txt](verification.txt).

### Reproduce the selected Lean 4 checks

Run the following with Lean 4.33.1 available (no Mathlib checkout required):

```sh
sh lean/check.sh
```

[Verification notes](lean/README.md) map the manuscript to all 27 formal
declarations in `lean/TierFourLifts.lean` (zero `Classical.choice` across the
entire file). [Recorded output](lean/check-output.txt) includes the toolchain
version and full axiom reports. File hashes for this copy are in
[SHA256SUMS](SHA256SUMS).

## Status and disclosure

This is an unrefereed preprint and has not undergone human peer review. The
written proof has undergone model-assisted adversarial audit. Human peer review
and an end-to-end Lean 4 formalization of Theorem 1.1 remain outstanding.

Scope of each verification layer:

- `verify.py` (with `witness_data.py`) certifies in exact zero-float pure
  standard-library Python arithmetic (guarded by an AST self-audit confirming
  0 float literals, 0 `float()` calls, and 0 `/` operators across both files)
  all Stage-1 unequal-interval word spaces (32 words at $k = 9$, 500 words at
  $k = 12$), all 70,966 unclipped polygons of `TWELVE` at $k = 12$ and all
  18,310 arrangement vertices at $k = 13$, the 62-node Stage-2 binary tree and
  all 2,187 ($u_3$) plus 4,125 ($u_5$) composite mod-45 words at $k = 13$, all
  Stage-2 and Stage-3 peeling duals and baselines, all four 512-word Stage-3
  Howell spaces over $\mathbb{Z}/8\mathbb{Z}$ ($k = 10..13$), terminal
  partition shapes, all 9 master-table rows ($k = 5..13$), and 13/13
  message-tagged adversarial negative controls.
- Lean 4.33.1 (`lean/TierFourLifts.lean`) machine-checks 27 declarations with
  zero `Classical.choice` (13 zero-axiom `decide` theorems, 2 `[propext]`
  theorems, and 12 `[propext, Quot.sound]` theorems): general one-sided dual,
  3-point $\Delta^2$, quadratic-cancellation, strict-cone, Stage-3
  odd/even-high sign, column-binning, Howell-pivot, and palindromic-obstruction
  theorems; all 32 words of Stage-1 $k = 9$; Step-1 bands and `TWELVE` zero-sum
  at $k = 12$; all 37-knot witness invariants at $k = 13$; the entire 62-node
  Stage-2 binary tree and 10 periodic leaves; the mod-45 CRT envelope and
  strict cones; all peeling duals and all four $\mathbb{Z}/8\mathbb{Z}$ Howell
  bases; all four Stage-3 means and strict rational gains; zero violating
  terminal shapes; and exact 24-term `atanh` master-table enclosures for all
  5 new world records (and all 4 Tier-3 baselines) with strict dominance over
  every prior record.
- The written proof (`main.tex` / `tier-four-lifts.pdf`) and cited literature
  establish Rankin's composition theorem, alphabet trimming, column binning,
  sum-of-squares lifting, and the thin-set random construction.

Zachary J. Lewis is the sole human author. The author credits **GPT-6.3 Astra**
(OpenAI), **Claude Fable 5.2** (Anthropic), and **Gemini 4 Neon** (Google) as
AI research assistants. AI tools helped develop the five Tier-4 constructions,
search for unequal-interval tables, integer duals, and odd-high Howell
reductions, run adversarial proof audits, prepare the manuscript, and write the
exact rational and Lean 4 checks.
