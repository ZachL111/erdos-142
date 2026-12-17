# Complete Tier-6 lower-bound world records (33 <= k <= 64) for Erdos Problem #142: matched-knot tests, binary-ternary trees, repeated-root peeling, parity-shift slicing, Howell reductions, and mod-11 factorization

**Zachary J. Lewis** | Independent researcher

[zachthinksmedia@gmail.com](mailto:zachthinksmedia@gmail.com) | December 2026

[Read the paper](tier-six-lifts.pdf) | [LaTeX source](tier-six-lifts.tex) | [Exact verifier](verify.py) | [Witness data](witness_data.py) | [Lean checks](lean/README.md)

## Result

For $k \ge 3$, let $r_k(N)$ denote the maximum cardinality of a subset of
$\{1, \dots, N\}$ containing no nontrivial $k$-term arithmetic progression, and
write $n = \lceil \log_2 k \rceil$. For Tier 6 ($33 \le k \le 64$, $n = 6$),
Rankin's iterative digit-lifting composition with admissible stage densities
$\rho_{2^j} \in (0, 1)$ ($0 \le j \le 4$) and terminal degree-$32$ thin-set
exponent $\gamma_{k, 32}$ yields

$$
r_k(N) \ge N \cdot 2^{-(C_k + o(1))(\log_2 N)^{1/6}},
\qquad
C_k = 6 \left(32\,\gamma_{k, 32} \prod_{j=0}^{4} \log_2\!\left(\frac{1}{\rho_{2^j}}\right)\right)^{1/6}.
$$

This paper establishes **32 new certified Tier-6 ($n = 6$) lower-bound world
records** across every progression length $k = 33..64$, strictly improving the
live 16 December 2026 Tier-6 benchmark of Donahue (`vandermonde_tier6`) on all
32 lengths by between `-1.620334` and `-2.455850` full units:

- **$k = 33..36$:** $C_k < 18.939776$ (`-2.151221` vs. Donahue's `21.090997`, `-44.20%` vs. O'Bryant's $6 \cdot 2^{5/2} \approx 33.941125$).
- **$k = 44$:** $C_{44} < 17.520059$ (`-2.455850` vs. Donahue's `19.975909`, largest absolute drop, `-48.38%` vs. O'Bryant).
- **$k = 58$:** $C_{58} < 14.931593$ (`-2.000555` vs. Donahue's `16.932148`, breaking below `15.0`, `-56.01%` vs. O'Bryant).
- **$k = 64$:** $C_{64} < 14.373336$ (`-1.766122` vs. Donahue's `16.139458`, `-57.65%` vs. O'Bryant).

Combined with our companion series across $k = 3..32$ (`two-regime-tower` for
$k = 3, 4$, `five-terms` and `periodic-lifts` for $k = 5..8$, `tier-four-lifts`
for $k = 9..13$, and `higher-k-lifts` for $k = 14..32$), these 32 results
complete a **62-out-of-62 certified lower-bound sweep across every length
$k = 3..64$**.

Erdos Problem #142 remains open.

## Complete 32-row certified Tier-6 table ($k = 33..64$)

Every certified constant $C_k$ below is a provable strict rational $10^{-6}$
upper bound verified via exact `atanh` logarithm enclosures (28-term in
`verify.py`, 24-term in `lean/TierSixLifts.lean`). O'Bryant's uniform Tier-6
baseline is $C_k^{\mathrm{OB}} = 6 \cdot 2^{5/2} \approx 33.941125$.

| $k$ | $\rho_1$ | $\rho_2$ | $\rho_4$ | $\rho_8$ | $\rho_{16}$ | $\gamma_{k,32}$ | **Certified $C_k$** | Donahue $C_k$ | Delta | vs. O'Bryant |
|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| 33 | `9/10` | `613/1120` | `1/5` | `7421/583200` | `1/65536` | `1` | **`18.939776`** | `21.090997` | `-2.151221` | `-44.20%` |
| 34 | `9/10` | `613/1120` | `1/5` | `7421/583200` | `1/65536` | `1` | **`18.939776`** | `21.090997` | `-2.151221` | `-44.20%` |
| 35 | `9/10` | `613/1120` | `1/5` | `7421/583200` | `1/65536` | `1` | **`18.939776`** | `21.090997` | `-2.151221` | `-44.20%` |
| 36 | `9/10` | `613/1120` | `1/5` | `7421/583200` | `1/65536` | `1` | **`18.939776`** | `21.090997` | `-2.151221` | `-44.20%` |
| 37 | `9/10` | `613/1120` | `1/5` | `7421/583200` | `1/65536` | `8/9` | **`18.571604`** | `20.191938` | `-1.620334` | `-45.28%` |
| 38 | `10/11` | `387/700` | `1/5` | `7421/583200` | `1/65536` | `8/9` | **`18.212696`** | `20.191938` | `-1.979242` | `-46.34%` |
| 39 | `10/11` | `387/700` | `1/5` | `37249/2916000` | `1/65536` | `16/19` | **`18.046644`** | `20.010802` | `-1.964158` | `-46.83%` |
| 40 | `10/11` | `387/700` | `1/5` | `37249/2916000` | `1/65536` | `16/19` | **`18.046644`** | `20.010802` | `-1.964158` | `-46.83%` |
| 41 | `10/11` | `387/700` | `1/5` | `37249/2916000` | `1/65536` | `5/6` | **`18.015176`** | `20.010802` | `-1.995626` | `-46.92%` |
| 42 | `10/11` | `387/700` | `1/5` | `37249/2916000` | `1/65536` | `4/5` | **`17.893023`** | `20.010802` | `-2.117779` | `-47.28%` |
| 43 | `10/11` | `387/700` | `1/5` | `37249/2916000` | `1/65536` | `4/5` | **`17.893023`** | `19.975909` | `-2.082886` | `-47.28%` |
| 44 | `10/11` | `863/1500` | `1/5` | `13/800` | `1/65536` | `4/5` | **`17.520059`** | `19.975909` | `-2.455850` | `-48.38%` |
| 45 | `10/11` | `863/1500` | `1/5` | `13/800` | `1/65536` | `4/5` | **`17.520059`** | `19.429800` | `-1.909741` | `-48.38%` |
| 46 | `10/11` | `863/1500` | `1/5` | `1/25` | `1/65536` | `4/5` | **`16.814191`** | `18.730040` | `-1.915849` | `-50.46%` |
| 47 | `10/11` | `863/1500` | `1/5` | `1/25` | `1/65536` | `4/5` | **`16.814191`** | `18.730040` | `-1.915849` | `-50.46%` |
| 48 | `10/11` | `6059/10500` | `1/5` | `1/25` | `1/65536` | `3/4` | **`16.619346`** | `18.730040` | `-2.110694` | `-51.03%` |
| 49 | `10/11` | `6059/10500` | `1/5` | `1/25` | `1/65536` | `3/4` | **`16.619346`** | `18.286901` | `-1.667555` | `-51.03%` |
| 50 | `10/11` | `6059/10500` | `1/5` | `1/25` | `37/218700` | `3/4` | **`15.955637`** | `17.591584` | `-1.635947` | `-52.99%` |
| 51 | `10/11` | `6059/10500` | `1/5` | `1/25` | `91/492075` | `3/4` | **`15.928263`** | `17.591584` | `-1.663321` | `-53.07%` |
| 52 | `10/11` | `6077/10500` | `1/5` | `1/25` | `91/492075` | `3/4` | **`15.913909`** | `17.591584` | `-1.677675` | `-53.11%` |
| 53 | `10/11` | `6077/10500` | `1/5` | `1/25` | `91/492075` | `2/3` | **`15.604557`** | `17.249620` | `-1.645063` | `-54.02%` |
| 54 | `10/11` | `6077/10500` | `1/5` | `1/25` | `383/1968300` | `2/3` | **`15.589124`** | `17.249620` | `-1.660496` | `-54.07%` |
| 55 | `10/11` | `6077/10500` | `1/5` | `1/25` | `383/1968300` | `2/3` | **`15.589124`** | `17.249620` | `-1.660496` | `-54.07%` |
| 56 | `10/11` | `487/840` | `1/5` | `1/25` | `482/2460375` | `2/3` | **`15.578854`** | `17.249620` | `-1.670766` | `-54.10%` |
| 57 | `10/11` | `487/840` | `1/5` | `1/25` | `482/2460375` | `3/5` | **`15.307676`** | `16.932148` | `-1.624472` | `-54.90%` |
| 58 | `10/11` | `487/840` | `1/4` | `1/25` | `482/2460375` | `3/5` | **`14.931593`** | `16.932148` | `-2.000555` | `-56.01%` |
| 59 | `10/11` | `487/840` | `1/4` | `1/25` | `482/2460375` | `3/5` | **`14.931593`** | `16.932148` | `-2.000555` | `-56.01%` |
| 60 | `10/11` | `487/840` | `1/4` | `1/25` | `973/4920750` | `3/5` | **`14.928883`** | `16.932148` | `-2.003265` | `-56.02%` |
| 61 | `10/11` | `487/840` | `1/4` | `1/25` | `973/4920750` | `3/5` | **`14.928883`** | `16.932148` | `-2.003265` | `-56.02%` |
| 62 | `10/11` | `4631/7800` | `1/4` | `1/25` | `163/820125` | `3/5` | **`14.816801`** | `16.932148` | `-2.115347` | `-56.35%` |
| 63 | `10/11` | `4631/7800` | `1/4` | `1/25` | `163/820125` | `4/7` | **`14.696804`** | `16.932148` | `-2.235344` | `-56.70%` |
| 64 | `10/11` | `4631/7800` | `1/4` | `1/25` | `163/820125` | `1/2` | **`14.373336`** | `16.139458` | `-1.766122` | `-57.65%` |

## Reading the argument

1. **Section 1.** States Theorem 1.1, presents the full 32-row Tier-6 master
   table ($k = 33..64$), summarizes the 62-out-of-62 certified sweep across
   $k = 3..64$, and outlines the six mechanisms.
2. **Section 2.** Proves Lemma 2.1 (exact double-reflection involution
   $(a, b, s) \leftrightarrow (a_{\mathrm{dual}}, b, s_{\mathrm{dual}})$) and
   Theorem 2.2 (matched-knot quadratic-augmented Stage-1 tests at exact
   $\theta = 1$, certifying $\rho_1 = 9/10$ at $k = 31$ and $\rho_1 = 10/11$ at
   $k = 38$, both with lift modulus $M_r = 2,520$).
3. **Section 3.** Proves Theorem 3.1 (Binary-Ternary Farkas trees above $1/2$
   at $U_{\max} \in \{4/7, 7/12, 8/13\}$, totaling $4,917$ pruned nodes with
   Fine-Wilf pure periodicity and exact $p_{\mathrm{kill}}$-orbit lists) and
   Theorem 3.2 (seven two-sided row-by-row unequal-interval lifts across
   $62,044$ mod-$m$ words, raising $\rho_2$ from $613/1120$ to $4631/7800$).
4. **Section 4.** Proves Theorem 4.1 (exact $Q_4 = \Phi_2 \Phi_3 \Delta^4$
   binary trees at $U = 1/5$ and $U = 1/4$, classifying all three binary
   span-$1/5$ orbits of $p = 5$ and lifting directly to $\rho_4 = 1/4$ at
   $k = 58 = K(4, \{2, 3, 5\})$).
5. **Section 5.** Proves Lemma 5.1 (repeated-root one-polynomial coprime
   peeling), Theorem 5.2 (Regime I: 5-step peel, slicer $\Phi_2^3 \Delta^9$,
   12 monotone mixed-$(u_2 + u_3)$ duals, two $m = 27$ Regime B Howell lifts
   across $354,294$ words, and direct $\rho_8 = 13/800$ at $k = 44, 45$), and
   Theorem 5.3 (Regime II: Parity-Shift $q = 4$ peel with $h_{\mathrm{p4,large}}$
   ratio $181/4$ and $181/12 \le 25$, 25 exact boundary duals for $\Phi_5$, and
   exact $\rho_8 = 1/25$ at $k = 46 = K(8, \{2, 3\})$).
6. **Section 6.** Proves Theorem 6.1 (Stage-5 8-step repeated-root peel from
   $P_0$ of degree $47 < 50$, non-minimal $u_3$ exclusion via
   $\Phi_2^6 \Delta^{17}$, and six $m = 3$ Regime A Howell lifts across
   $39,366$ words pushing $\rho_{16}$ past $1/6561$ up to $163/820125$).
7. **Section 7.** Proves Theorem 7.1 (Prime-Shifted $p = 37$
   Connected-Component theorem over $\mathbb{F}_{2^{61} - 1}$ across
   $7,036,270$ subsets), documents Remark 7.2 (closing the uncovered $(1, 8)$
   shape gap at $k = 39, 40$), and proves Theorem 7.3 (Mod-11 Block-Diagonal
   theorem using exhaustive $\mathbb{F}_{11}$ classification, local-ring
   Lagrange interpolation, and linear Meet-in-the-Middle over
   $\mathbb{F}_{2^{61} - 1}$, certifying $\gamma_{57..62, 32} = 3/5$ and
   $\gamma_{63, 32} = 4/7$), alongside pigeonhole bounds ($k = 45, 49, 53$) and
   the even-endpoint bound $\gamma_{64, 32} = 1/2$.
8. **Section 8.** Completes the proof of Theorem 1.1 and documents the
   zero-float, zero-`/` Python verifier (`17/17` negative controls), all 27
   zero-`Classical.choice` Lean 4.33.1 declarations, and verification scope.

## Files in this package

| File | Description |
|---|---|
| [tier-six-lifts.pdf](tier-six-lifts.pdf) | Compiled 20-page manuscript (zero LaTeX warnings, zero overfull/underfull hboxes) |
| [tier-six-lifts.tex](tier-six-lifts.tex) | Pure 7-bit ASCII LaTeX source with embedded bibliography |
| [verify.py](verify.py) | Standalone zero-float, zero-`/` pure-stdlib Python exact rational verifier (17 negative controls) |
| [witness_data.py](witness_data.py) | Pure integer/tuple witness tables imported by `verify.py` (zero floats, zero `/`, zero imports) |
| [verification.txt](verification.txt) | Recorded end-to-end output of `/usr/bin/python3 -I -B verify.py` |
| [lean/TierSixLifts.lean](lean/TierSixLifts.lean) | Standalone Mathlib-free Lean 4.33.1 formalization (27 declarations, zero `Classical.choice`) |
| [lean/check.sh](lean/check.sh) | Verification runner rejecting forbidden tokens, warnings, and `Classical.choice` |
| [lean/check-output.txt](lean/check-output.txt) | Recorded Lean 4.33.1 version and full `#print axioms` output |
| [lean/lean-toolchain](lean/lean-toolchain) | Pinned Lean toolchain (`leanprover/lean4:v4.33.1`) |
| [lean/README.md](lean/README.md) | Section-by-section mapping of all 27 Lean declarations to the manuscript |
| [README.md](README.md) | Package overview, 32-row table, reproduction commands, and disclosure |
| [LICENSE](LICENSE) | MIT License (2026 Zachary J. Lewis) |
| [.gitignore](.gitignore) | Ignore rules for local LaTeX, Python, and Lean build artifacts |
| [SHA256SUMS](SHA256SUMS) | SHA-256 manifest covering every distributed file in this package |

## Reproduction

### Verify package checksums

```sh
shasum -a 256 -c SHA256SUMS
```

### Reproduce the exact rational checks

Run with Python 3.9 or later (standard library only, zero floating-point
literals, zero `float()` calls, and zero `/` (`ast.Div`) operators across
`verify.py` and `witness_data.py`, enforced by a built-in AST self-audit;
assertions enabled, no `-O`):

```sh
/usr/bin/python3 -I -B verify.py
```

Expected output (aside from wall-clock elapsed seconds) is recorded in
[verification.txt](verification.txt).

### Reproduce the standalone Lean 4 checks

Run with Lean 4.33.1 available (no Mathlib checkout required):

```sh
sh lean/check.sh
```

or directly:

```sh
lean lean/TierSixLifts.lean
```

Full `#print axioms` output confirming zero `Classical.choice` across all 27
declarations is recorded in [lean/check-output.txt](lean/check-output.txt).

### Rebuild the PDF

Use Tectonic or a standard pdfLaTeX installation with Latin Modern fonts (no
shell escape or external figures required):

```sh
tectonic tier-six-lifts.tex
```

or

```sh
pdflatex -no-shell-escape -halt-on-error tier-six-lifts.tex
pdflatex -no-shell-escape -halt-on-error tier-six-lifts.tex
```

## Status and disclosure

This is an unrefereed preprint and has not undergone human peer review. The
written proof has undergone model-assisted adversarial audit. Human peer review
and an end-to-end Lean 4 formalization of Theorem 1.1 remain outstanding.

Scope of each verification layer:

- `verify.py` (with `witness_data.py`) certifies in exact zero-float, zero-`/`
  pure standard-library Python arithmetic (enforced by a built-in AST
  self-audit) both Stage-1 matched-knot arrangement spaces (`285,276` and
  `824,243` unique `b > 0` vertices), all three Stage-2 Binary-Ternary trees
  (`940 + 1,363 + 2,614` pruned nodes) and all seven two-sided lifts (`62,044`
  words), both Stage-3 `Q_4` trees (`29` and `287` pruned nodes), all Stage-4
  Regime I peels, 12 mixed duals, and `m = 27` Howell words (`354,294` words),
  all Stage-4 Regime II peels and 25-shift `Phi_5` duals, all Stage-5 peels,
  non-minimal `u_3` duals, and `m = 3` Howell words (`39,366` words), all
  Stage-6 shape coverage checks, `p = 37` projective hash runs (`7,036,270`
  subsets), and Mod-11 Lagrange/Meet-in-the-Middle checks (`881,596` right-half
  states), all 32 Tier-6 Rankin inequalities, and `17/17` message-tagged
  adversarial negative controls.
- Lean 4.33.1 (`lean/TierSixLifts.lean`) independently machine-checks 27
  declarations with zero `Classical.choice` (14 zero-axiom `[]`, 5 `[propext]`,
  and 8 `[propext, Quot.sound]`): Stage-1 exact-affine cancellation,
  double-reflection involution, and both matched-knot grids; Stage-2
  Binary-Ternary range and two-sided dual bounds, Fine-Wilf overlaps, 6 orbits,
  and 7 bucket tables; Stage-3 `Q_4` norm, `K(4, {2, 3, 5}) = 58`, period-5
  circulant, and complete 29-node `U = 1/5` DFS; Stage-4 scale-invariant
  `q = 2` peel, Parity-Shift Orbit-2 algebra, all 5 Regime-I peels, all 12
  mixed duals, the full Regime-II `rho_8 = 1/25` proof (`K(8, {2, 3}) = 46`,
  `h_p4_large` `181/4`, all 25 `Phi_5` duals), and `Z/27Z` Howell bases;
  Stage-5 `P_0` degree `47 < 50`, all 8 peels, all 6 non-minimal `u_3` duals,
  all 6 lift means, and `Z/3Z` Howell bases; Stage-6 Lucas-Lehmer primality of
  `P_61 = 2^61 - 1`, exhaustive `F_11` classification on `L in {5, 6}`,
  automated shape coverage and `k = 39, 40` gap audit, and `k = 64 -> 1/2`
  graph algebra; and exact 24-term `atanh` enclosures certifying all 32/32
  Tier-6 world records and strict improvement over Donahue (2026).
- The written proof (`tier-six-lifts.tex` / `tier-six-lifts.pdf`) and cited
  literature establish Rankin's composition theorem, alphabet trimming,
  sum-of-squares lifting, and the terminal random and polynomial-graph
  constructions.

Zachary J. Lewis is the sole human author. The author credits **Gemini 4 Neon**
(Google) as an AI research assistant for this paper (and GPT-6.3 Astra, Claude
Fable 5.2, and Gemini 4 Neon across the companion series). AI tools assisted
with developing the six Tier-6 constructions, searching for matched-knot tables,
Farkas trees, integer duals, Howell reductions, and Mod-11 decompositions,
running adversarial proof audits, preparing the manuscript, and writing the
exact rational and Lean 4 checks.
