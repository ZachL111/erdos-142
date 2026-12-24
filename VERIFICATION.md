# Verification guide

[Research collection](README.md) | [Comparison](COMPARISON.md) | [SHA-256 manifest](SHA256SUMS)

## Reproduce the checks

Run these commands from the repository root with Python 3.9 or later (3.10 or later for `recorded-products`, `projected-sums` and `shortened-transport`, 3.11 or later for `tower-interpolation`) and Lean 4.33.1. No external Python packages or Mathlib checkout are needed. The Lean scripts can use `LEAN=/path/to/lean` or the toolchain file in their directory.

```sh
python3 -I -B recorded-products/verify.py
python3 -I -B projected-sums/verify.py
python3 -I -B shortened-transport/verify.py
python3 -I -B conditional-columns/verify.py
python3 -I -B vector-moments/verify.py
python3 -I -B mixed-moments/verify.py
python3 -I -B predictable-columns/verify.py
python3 -I -B conditional-splitting/verify.py
python3 -I -B double-compression/verify.py
python3 -I -B histogram-pricing/verify.py
python3 -I -B multiscale-restriction/verify.py
python3 -I -B higher-arity-interpolation/verify.py
python3 -I -B replica-permutation/verify.py
python3 -B coupled-skipping/verify.py
python3 -I -B tower-interpolation/verify.py --rebuild --controls
python3 -I -B two-regime-tower/verify.py --controls --sanity
python3 -I -B slope-memory-tower/verify.py --controls --sanity
python3 -B premarked-tower/verify.py --controls --sanity
python3 -I -B paired-quadratic-lifts/verify.py
python3 -I -B symmetric-quadratic-lift/verify.py
python3 -I -B tier-six-lifts/verify.py
python3 -I -B tier-four-lifts/verify.py
python3 -I -B higher-k-lifts/verify.py
python3 -B signed-tower/verify.py
python3 -B five-terms/finite.py
python3 -B periodic-lifts/affine.py
python3 -B periodic-lifts/quadratic.py
python3 -B periodic-lifts/quartic.py
python3 -B periodic-lifts/verify.py
python3 -I -B coefficients.py
sh recorded-products/lean/check.sh
sh projected-sums/lean/check.sh
sh shortened-transport/lean/check.sh
sh conditional-columns/lean/check.sh
sh vector-moments/lean/check.sh
sh mixed-moments/lean/check.sh
sh predictable-columns/lean/check.sh
sh conditional-splitting/lean/check.sh
sh double-compression/lean/check.sh
sh histogram-pricing/lean/check.sh
sh multiscale-restriction/lean/check.sh
sh higher-arity-interpolation/lean/check.sh
sh replica-permutation/lean/check.sh
sh coupled-skipping/lean/check.sh
sh tower-interpolation/lean/check.sh
sh two-regime-tower/lean/check.sh
sh slope-memory-tower/lean/check.sh
sh premarked-tower/lean/check.sh
sh paired-quadratic-lifts/lean/check.sh
sh symmetric-quadratic-lift/lean/check.sh
sh tier-six-lifts/lean/check.sh
sh tier-four-lifts/lean/check.sh
sh higher-k-lifts/lean/check.sh
sh repeated-smoothing/lean/check.sh
sh five-terms/check.sh
sh cubic-bsg/check.sh
sh half-circle/check.sh
sh weighted-rectangles/check.sh
```

Use `shasum -a 256 -c SHA256SUMS` on macOS or `sha256sum -c SHA256SUMS` on Linux to check the files in this revision. The top-level manifest omits itself. It describes the distributed files. Rebuilding a PDF may change its metadata.

## What the tests establish

| Work | Reproduced result | What still depends on the written proof |
|---|---|---|
| [Weighted sampling](recorded-products/) | The [exact verifier](recorded-products/verification.txt) checks the six continuous comparisons by triangles, the separate last case, controls and the generated Lean inputs and statements. The [Lean supplement](recorded-products/lean/README.md) checks the finite table conditions and proves the signed budget, slope allocation and integer rules for affine bounds and bisection. [Lean output](recorded-products/lean/check-output.txt) | Transfer to the common law, the five estimates, the translation to the numerical comparison and the interval theorem |
| [Projected sums](projected-sums/) | The [exact verifier](projected-sums/verification.txt) checks all eight continuous comparisons on closed prisms, the last case, negative controls and the generated Lean sources. The [Lean supplement](projected-sums/lean/README.md) checks the finite table conditions and proves the integer rules for affine lower bounds, bisection and triangular prisms. [Lean output](projected-sums/lean/check-output.txt) | Selection, the law on projections, the four estimates, the reduction to rational comparisons and the interval theorem |
| [Shorter lists](shortened-transport/) | The [exact verifier](shortened-transport/verification.txt) checks both tables, the two minima, nine negative controls and the generated Lean sources. The [Lean supplement](shortened-transport/lean/README.md) checks the scaled integer comparisons for 61 cuts, including all 367 cut and size combinations, and the list price inequality on a common integer scale. [Lean output](shortened-transport/lean/check-output.txt) | Uniform sum length, the cover, return and sampling estimates, the reduction to the finite tests and the interval theorem |
| [Conditional columns](conditional-columns/) | The [exact verifier](conditional-columns/verification.txt) checks the masked estimates, both projection cases, 255 scalar evaluations, unbounded directions, nine negative controls and the interval costs. The [Lean supplement](conditional-columns/lean/README.md) checks 28 deductions. [Lean output](conditional-columns/lean/check-output.txt) | Erasure, conditional moments, sampling, the reduction to finitely many inequalities and the interval argument |
| [Vector moments](vector-moments/) | The [exact verifier](vector-moments/verification.txt) checks both projection cases, the scalar inequalities on the unbounded domain, seven negative controls and the interval costs. The [Lean supplement](vector-moments/lean/README.md) checks 19 finite deductions. [Lean output](vector-moments/lean/check-output.txt) | Projection, vector moments, sampling, Fourier and entropy estimates and passage to integers |
| [Mixed moments](mixed-moments/) | The [exact verifier](mixed-moments/verification.txt) checks the parameters, scalar inequalities, unbounded directions, four negative controls and the interval costs. The [Lean supplement](mixed-moments/lean/README.md) checks 15 finite deductions. [Lean output](mixed-moments/lean/check-output.txt) | List representation, sampling, moment comparison, entropy and Fourier estimates and passage to integers |
| [Predictable columns](predictable-columns/) | The [exact verifier](predictable-columns/verification.txt) checks the column exponents, parameter inequalities, scalar domains, three negative controls and the interval parameters. The [Lean supplement](predictable-columns/lean/README.md) checks 14 finite deductions. [Lean output](predictable-columns/lean/check-output.txt) | Conditional probabilities, sampling, tensor and entropy estimates, the projection argument and the interval deduction |
| [Conditional splitting](conditional-splitting/) | The [exact verifier](conditional-splitting/verification.txt) checks moment exponents, rational margins, the scalar domains, three negative controls and the transfer parameters. The [Lean supplement](conditional-splitting/lean/README.md) checks 17 finite deductions. [Lean output](conditional-splitting/lean/check-output.txt) | Conditional splitting, kernel and tensor estimates, sampling, entropy arguments and the interval deduction |
| [Double compression](double-compression/) | The [exact verifier](double-compression/verification.txt) checks the scalar domains, rational margins, 48 sampling cases, two negative controls and the transfer parameters. The [Lean supplement](double-compression/lean/README.md) checks 26 finite spectral, algebraic and scalar deductions. [Lean output](double-compression/lean/check-output.txt) | Tensor and projection estimates, adaptive sampling in general, entropy arguments, physical reduction and interval transfer |
| [Histogram entropy](histogram-pricing/) | The [exact verifier](histogram-pricing/verification.txt) checks rational margins, 10 finite laws, 124 overlap expansions, 1,024 count reconstructions and nine negative controls. The [Lean supplement](histogram-pricing/lean/README.md) checks 21 algebraic and combinatorial deductions. [Lean output](histogram-pricing/lean/check-output.txt) | Information estimates, optimization, recursive construction, passage to lists, physical bounds and interval transfer |
| [Multiscale restriction](multiscale-restriction/) | The [exact verifier](multiscale-restriction/verification.txt) checks 191 experiments at 100 scales, the minimum for all 101 labels, both contact cases, five rejection tests and an interior minimum. The [Lean supplement](multiscale-restriction/lean/README.md) checks selected algebraic deductions and parameter inequalities. [Lean output](multiscale-restriction/lean/check-output.txt) | Matrix and tensor estimates, nested selection, insertion laws, entropy and cover arguments, the finite reduction, contacts and interval transfer |
| [Higher-arity interpolation](higher-arity-interpolation/) | The [rational verifier](higher-arity-interpolation/verification.txt) checks both parameter choices, 25 edge quadratics, the tails, the high cutoffs, both contact cases and ten negative controls. The [two Lean files](higher-arity-interpolation/lean/README.md) check 18 declarations covering selected algebraic reductions and exact rational certificates. [Lean output](higher-arity-interpolation/lean/check-output.txt) | Analytic estimates, packing, interpolation, sampling and entropy inequalities, the reduction to finitely many edges, contact extraction and interval transfer |
| [Replica-permutation shuffling and coupled skipping](replica-permutation/) | The zero-float [exact rational verifier](replica-permutation/verification.txt) certifies the replica-permutation $\lambda_2$ upgrade, finite-state (B1)/(B2) and coupling identities, all rational margins for $A_0=1.7338$, $A_0=1.7339$, the $\rho \in \{3/4, 1/2, 1/4\}$ curve, and the universal $12/7$ theorem up to $u \le 36/35$ ($\rho \in [0, 1/5]$), plus 7 tagged negative controls. The four [Lean files](replica-permutation/lean/README.md) check 22 declarations including `(B1)+(B2)` elimination, coupled skipping, three-way blend identities, contact assembly, and 5 zero-axiom kernel `decide` margin certificates. [Lean output](replica-permutation/lean/check-output.txt) | Analytic estimates, Bohr hosts, entropy transport, contact extraction, count-group interpolation, probabilistic replica-permutation shuffling and skipping, interval transfer |
| [Multi-slot shuffling and coupled skipping](coupled-skipping/) | The [exact rational verifier](coupled-skipping/verification.txt) certifies all finite rational margins for $A_0=1.7351$, $A_0=1.7352$, and $12/7$ with zero float tolerances. The four [Lean files](coupled-skipping/lean/README.md) check Gibbs-shuffle elimination, coupled-skipping rearrangement and monotonicity, three-way blend identities, and abstract plus exact-integer contact assembly. [Lean output](coupled-skipping/lean/check-output.txt) | Analytic estimates, Bohr hosts, entropy transport, contact extraction, count-group interpolation, probabilistic skipping, interval transfer |
| [Interpolation in the two-regime torus tower](tower-interpolation/) | [Exact checks](tower-interpolation/verification.txt) rebuild the original profile and 4,096 heights, evaluate 217 marked samples, check all residual inequalities and reject six controls. [Lean](tower-interpolation/lean/README.md) checks 17 selected deductions. | Signed endpoint comparison, concavity, integration formulas, passage to integers and optimization of schedules. |
| [Two-regime split-class signed-displacement torus towers](two-regime-tower/) | The zero-float [exact rational verifier](two-regime-tower/verification.txt) certifies the 89,617-node fixed-point operator inequality at $n=98{,}304$ for $\lambda=0.58051852769$, independent uncached replay of all 50 marked and 282 pre-marked knots across both parent classes (332/332), piecewise all-$t$ marked concavity across the tent vertex $t_* = 7T/24$, cubic concave slope envelope with unified quartic/quintic curvature terms and minimax quadratic proxy, 24-term `atanh` logarithm conversion ($C_{4c} < 2.505331886$), 16/16 negative controls, and finite-depth 3-AP-freeness sanity tests. The two [Lean files](two-regime-tower/lean/README.md) check 31 declarations covering parent-class splitting Case-1/Case-2 inequalities, tent vertex consistency, all 47 dual-phase tiers across both parent classes, cubic slope concavity and $x_\dagger$ dominance, and exact 24-term `atanh` logarithm bounds (zero `Classical.choice` in `ExactLogBounds.lean`). [Lean output](two-regime-tower/lean/check-output.txt) | Continuous Fubini and Lebesgue operator reduction, compact trimming (Lemma 3.3), and the random affine map transfer to $\{1,\dots,N\}$ |
| [Linear-slope lower-floor memory towers](slope-memory-tower/) | The zero-float [exact rational verifier](slope-memory-tower/verification.txt) certifies the 67,297-node fixed-point operator inequality at $n=73{,}728$ for $\lambda=0.580518525$, independent uncached replay of all 19 marked and 93 pre-marked knots (112/112), continuous all-$t$ marked domain bounds, LP-optimal quadratic slope envelope and unified signed cubic memory bounds, 24-term `atanh` logarithm conversion ($C_{4c} < 2.505331897$), 13/13 negative controls, and finite-depth 3-AP-freeness sanity tests. The two [Lean files](slope-memory-tower/lean/README.md) check 26 declarations covering linear-$x$ lower-floor surplus identities, Case-1 cancellation, $b(0)$-tightened parent monotonicity, affine-vs-convex marked legality, all 31 dual-phase tiers across all 33 parent classes, and the exact 24-term `atanh` logarithm bounds (zero `Classical.choice` in `ExactLogBounds.lean`). [Lean output](slope-memory-tower/lean/check-output.txt) | Continuous Fubini and Lebesgue operator reduction, compact trimming (Lemma 3.3), and the random affine map transfer to $\{1,\dots,N\}$ |
| [Pre-marked sigma-asymmetric torus towers](premarked-tower/) | The [exact rational verifier](premarked-tower/verification.txt) certifies the 67,555-node fixed-point operator inequality at $n=73{,}728$ for $\lambda=0.580518489$, independent uncached replay of all 19 marked and 54 pre-marked knots, quadratic slope envelope and chi bounds, 24-term `atanh` logarithm conversion, 11/11 negative controls, and finite-depth 3-AP-freeness sanity tests. The two [Lean files](premarked-tower/lean/README.md) check the generalized pre-marked/marked surplus identities, Carry $-1$ conservation, memory-reset invariance, Case-2 positivity, all 18 tier and four chord inequalities, and the exact 24-term `atanh` logarithm bounds (zero `Classical.choice` in `ExactLogBounds.lean`). [Lean output](premarked-tower/lean/check-output.txt) | Continuous Fubini and Lebesgue operator reduction, compact trimming (Lemma 3.3), and the random affine map transfer to $\{1,\dots,N\}$ |
| [Paired quadratic lifts](paired-quadratic-lifts/) | The [exact verifier](paired-quadratic-lifts/verification.txt) checks areas, strip tests, a second exclusion test using signed divided differences, rational coefficient intervals, seven altered inputs and two relaxed examples. The [Lean file](paired-quadratic-lifts/lean/README.md) checks 15 declarations covering strip arithmetic, selected integer deductions and rational comparisons. [Lean output](paired-quadratic-lifts/lean/check-output.txt) | Real-variable exclusions, integer transfer, analytic series bounds and cited inputs |
| [A symmetric quadratic lift](symmetric-quadratic-lift/) | The [exact verifier](symmetric-quadratic-lift/verification.txt) checks eight-position displacements, equality classes, marker profiles, curvature bounds, relaxed controls and rational enclosures of both coefficients. The [Lean source](symmetric-quadratic-lift/lean/README.md) checks 12 selected integer and rational deductions including interval exclusions. [Lean output](symmetric-quadratic-lift/lean/check-output.txt) | Projection to exact coincidences, analytic estimates, binning, integer transfer and cited inputs |
| [Tier-6 lifts](tier-six-lifts/) | The zero-float, zero-`/` [exact verifier](tier-six-lifts/verification.txt) (with built-in AST self-audit across `verify.py` and `witness_data.py`) certifies both Stage-1 matched-knot arrangement spaces ($285{,}276$ and $824{,}243$ unique $b > 0$ vertices), all three Stage-2 Binary-Ternary trees ($940 + 1{,}363 + 2{,}614 = 4{,}917$ pruned nodes) and seven two-sided lifts ($62{,}044$ words), both Stage-3 $Q_4$ trees ($29$ and $287$ pruned nodes), Stage-4 Regime I peels, 12 mixed duals, and $m = 27$ Howell lifts ($354{,}294$ words) plus Stage-4 Regime II Parity-Shift $q = 4$ peels and 25 $\Phi_5$ boundary duals ($\rho_8 = 1/25$), Stage-5 8-step peels, 6 non-minimal $u_3$ duals, and six $m = 3$ Howell lifts ($39{,}366$ words), Stage-6 shape coverage, $p = 37$ projective hash runs ($7{,}036{,}270$ subsets), and Mod-11 Lagrange/Meet-in-the-Middle checks ($881{,}596$ right-half states), all 32 Tier-6 world records ($k = 33, \dots, 64$, extending the sweep to 62/62 across $k = 3, \dots, 64$), and 17/17 message-tagged adversarial negative controls. The [Lean file](tier-six-lifts/lean/README.md) machine-checks 27 declarations in Lean 4.33.1 with zero `Classical.choice` across the entire file (14 zero-axiom, 5 `propext`-only, 8 `propext`+`Quot.sound`). [Lean output](tier-six-lifts/lean/check-output.txt) | Rankin's composition theorem, alphabet trimming, column binning, sum-of-squares lifting, and the terminal thin-set random and polynomial-graph constructions |
| [Tier-4 lifts](tier-four-lifts/) | The zero-float, zero-`/` [exact verifier](tier-four-lifts/verification.txt) certifies the $k = 9$ 32-word unequal-interval lift, the $k = 12$ 500-word period-5 exclusion plus 30-bit restricted piecewise-linear certificate over 70,966 unclipped polygons, the $k = 13$ 37-knot matched-knot quadratic-augmented test ($\rho_1 = 5/6$), the 62-node $U_{\max} = 17/35$ Stage-2 binary tree and one-sided composite mod-45 CRT envelope lift ($\rho_2 = 12559/34650$), all four Stage-3 $\mathbb{Z}/8\mathbb{Z}$ Howell bases (even-high $k = 10, 12$ and odd-high $k = 11, 13$), all 9 rows $k = 5, \dots, 13$ (5 new certified Tier-4 records completing 30/30 across $k = 3, \dots, 32$), and 13/13 message-tagged adversarial negative controls. The [Lean file](tier-four-lifts/lean/README.md) machine-checks 27 declarations with zero `Classical.choice` across the entire file (13 zero-axiom, 2 `propext`-only, 12 `propext`+`Quot.sound`). [Lean output](tier-four-lifts/lean/check-output.txt) | Rankin's composition theorem, alphabet trimming, column binning, sum-of-squares lifting, and the thin-set random construction |
| [Higher-k lifts](higher-k-lifts/) | The zero-float [exact verifier](higher-k-lifts/verification.txt) certifies all Stage-1 matched-knot arrangement vertices, Stage-2/3 binary-tree decompositions and two-sided word tables, Stage-4 exact Howell modular reductions over $\mathbb{Z}/16\mathbb{Z}$ and $\mathbb{Z}/27\mathbb{Z}$, exhaustive Stage-5 shape-and-component coverage and $\mathbb{F}_{1000003}$ rank exclusions, all 28 master-table rows ($k = 5, \dots, 32$, 20 new certified records), and 10/10 adversarial negative controls. The [Lean file](higher-k-lifts/lean/README.md) machine-checks 24 declarations with zero `Classical.choice` across the entire file (Stage-1 exact-affine cancellation, Howell invariants, mod-17 Frobenius binomials and component rank, and exact `atanh` certification of all 20 new records). [Lean output](higher-k-lifts/lean/check-output.txt) | Rankin's composition theorem, alphabet trimming, column binning, sum-of-squares lifting, and the thin-set random construction |
| [Repeated smoothing](repeated-smoothing/lean/README.md) | The four files check selection, budget inequalities, moment choice and abstract iteration under stated hypotheses. [Output](repeated-smoothing/lean/check-output.txt) | Analytic estimates, Bohr sets, repeated smoothing, production of the iteration hypotheses, interval transfer |
| [A logarithmic saving](rank-saving/) | Model-assisted mathematical review of the separate sixth-root argument | All analytic and counting steps, including the energy split in Section A6 |
| [Signed displacements](signed-tower/) | The exact rational verifier checks 64,007 evaluations and the final logarithm estimate. [Output](signed-tower/verification.txt) | Geometry, control between the test points, induction on depth and transfer |
| [Two-thirds alphabet](five-terms/) | [Lean](five-terms/check-output.txt) checks the local rational inequality after clearing denominators and the single-row bin estimate. [Finite tests](five-terms/finite-output.txt) check all relevant rows through modulus 120 and three digit examples. | General counting and lifting, quadratic avoidance and asymptotic optimization |
| [Periodic components](periodic-lifts/) | Four exact programs check affine regions, quadratic masks, quartic labels and the exceptional partition at length fifteen. | General decomposition, passage to the digit map, graph construction, asymptotic optimization |
| [Fourier coefficients at the half-circle threshold](half-circle/) | [Lean](half-circle/check-output.txt) bounds the weighted count of accepted binary strings, assuming at most one viable branch at each forced choice. | Sumset and Fourier estimates, torus translations, verification of the forced choices, probabilities and moment bounds |
| [Cubic BSG](cubic-bsg/) | [Lean](cubic-bsg/check-output.txt) verifies the signed entropy comparisons from the stated Shannon properties, conditional independence and marginal equalities, and the scalar deduction of the cubic bound. | Entropy properties, the coupling and scaling arguments, large multiplicities, cross-entropy estimates and the application to progressions |
| [Weighted rectangles](weighted-rectangles/) | [Lean](weighted-rectangles/check-output.txt) checks six algebraic implications or identities over an abstract ring. | Combinatorial, entropy and probabilistic arguments providing the hypotheses |
| [Rankin constants](rankin-constants/) and [Fourier mixing](logarithmic-mixing/) | Model-assisted mathematical review of the arguments | The written proofs and their stated external inputs |
| [Comparison](coefficients.txt) | The decimal calculation reproduces the table from the listed densities across all 62 lengths $k = 3, \dots, 64$. | Validity, range and interpretation of each bound |

The formal files print axiom reports for selected declarations. The reports contain only standard Lean foundational axioms. The checks neither replace expert review nor formalize the main asymptotic bounds in full.

<!-- lean-status:begin (generated; do not edit by hand) -->
## Period-six checks

Run `python3 -I -B period-six-lifts/verify.py` for the [finite checks](period-six-lifts/verification.txt) and `sh period-six-lifts/lean/check.sh` for the [five Lean deductions](period-six-lifts/lean/check-output.txt). The [reproduction instructions](period-six-lifts/) distinguish the arithmetic checks from the paper's proof of the analytic transfer. The full result has no Lean verification claim.

## Lean proofs

Generated on 19 December 2026 from the [status table](https://github.com/ZachL111/lean-proofs/blob/3ca5866d22426c969046dabbd81bb665df4c8abd/STATUS.md) of the Lean development at commit `3ca5866`. A statement counts as proved in full when a Lean 4 theorem states it as the paper does, the proof depends on no axioms beyond Lean's standard three, and the Lean statement was compared with the paper by a reviewer that did not write the proof. The reviewers were AI models; expert review remains open. Counts include lemmas. A line says nothing about statements it does not count as proved.

| Work | Lean status | Lean module |
|---|---|---|
| [Conditional columns](conditional-columns/) | Not yet verified |  |
| [Conditional splitting](conditional-splitting/) | Not yet verified |  |
| [Multi-slot shuffling and coupled skipping](coupled-skipping/) | 6 of 87 statements proved in full | [`LeanProofs/E142/CoupledSkipping`](https://github.com/ZachL111/lean-proofs/tree/3ca5866d22426c969046dabbd81bb665df4c8abd/LeanProofs/E142/CoupledSkipping) |
| [Cubic BSG](cubic-bsg/) | Not yet verified |  |
| [Double compression](double-compression/) | Not yet verified |  |
| [Two-thirds alphabet](five-terms/) | Every statement of the paper is proved in full (4 of 4) | [`LeanProofs/E142/FiveTerms`](https://github.com/ZachL111/lean-proofs/tree/3ca5866d22426c969046dabbd81bb665df4c8abd/LeanProofs/E142/FiveTerms) |
| [Fourier coefficients at the half-circle threshold](half-circle/) | Not yet verified |  |
| [Higher-arity interpolation](higher-arity-interpolation/) | Not yet verified |  |
| [Higher-k lifts](higher-k-lifts/) | Not yet verified |  |
| [Histogram entropy](histogram-pricing/) | Not yet verified |  |
| [Fourier mixing](logarithmic-mixing/) | Not yet verified |  |
| [Mixed moments](mixed-moments/) | Not yet verified |  |
| [Multiscale restriction](multiscale-restriction/) | Not yet verified |  |
| [Paired quadratic lifts](paired-quadratic-lifts/) | Not yet verified |  |
| [Periodic components](periodic-lifts/) | 8 of 11 statements proved in full | [`LeanProofs/E142/PeriodicLifts`](https://github.com/ZachL111/lean-proofs/tree/3ca5866d22426c969046dabbd81bb665df4c8abd/LeanProofs/E142/PeriodicLifts) |
| [Predictable columns](predictable-columns/) | Not yet verified |  |
| [Pre-marked sigma-asymmetric torus towers](premarked-tower/) | Not yet verified |  |
| [A logarithmic saving](rank-saving/) | 2 of 3 statements proved in full | [`LeanProofs/E142/RankSaving`](https://github.com/ZachL111/lean-proofs/tree/3ca5866d22426c969046dabbd81bb665df4c8abd/LeanProofs/E142/RankSaving) |
| [Rankin constants](rankin-constants/) | Not yet verified |  |
| [Repeated smoothing](repeated-smoothing/) | Every statement of the paper is proved in full (6 of 6) | [`LeanProofs/E142/RepeatedSmoothing`](https://github.com/ZachL111/lean-proofs/tree/3ca5866d22426c969046dabbd81bb665df4c8abd/LeanProofs/E142/RepeatedSmoothing) |
| [Replica-permutation shuffling and coupled skipping](replica-permutation/) | 10 of 88 statements proved in full; 2 more verified, not yet published | [`LeanProofs/E142/ReplicaPermutation`](https://github.com/ZachL111/lean-proofs/tree/3ca5866d22426c969046dabbd81bb665df4c8abd/LeanProofs/E142/ReplicaPermutation) |
| [Signed displacements](signed-tower/) | 3 of 5 statements proved in full | [`LeanProofs/E142/SignedTower`](https://github.com/ZachL111/lean-proofs/tree/3ca5866d22426c969046dabbd81bb665df4c8abd/LeanProofs/E142/SignedTower) |
| [Linear-slope lower-floor memory towers](slope-memory-tower/) | Not yet verified |  |
| [A symmetric quadratic lift](symmetric-quadratic-lift/) | Not yet verified |  |
| [Tier-4 lifts](tier-four-lifts/) | Not yet verified |  |
| [Tier-6 lifts](tier-six-lifts/) | Not yet verified |  |
| [Interpolation in the two-regime torus tower](tower-interpolation/) | Not yet verified |  |
| [Two-regime split-class signed-displacement torus towers](two-regime-tower/) | Not yet verified |  |
| [Vector moments](vector-moments/) | Not yet verified |  |
| [Weighted rectangles](weighted-rectangles/) | Not yet verified |  |
| Bounds stated in the collection README | 4 of 10 statements proved in full | [`LeanProofs/E142/Readme`](https://github.com/ZachL111/lean-proofs/tree/3ca5866d22426c969046dabbd81bb665df4c8abd/LeanProofs/E142/Readme) |
| Coefficient table (`coefficients.txt`) | Not yet verified |  |

<!-- lean-status:end -->

## Rebuild the PDFs

For [Weighted sampling](recorded-products/), use the [three-pass build instructions](recorded-products/README.md#reproduce-the-checks). The paper postdates the separate Lean proofs table. Its interval theorem has no full Lean proof in this collection.

For [Projected sums](projected-sums/), use the [three-pass build instructions](projected-sums/README.md#reproduce-the-checks). The paper postdates the separate Lean proofs table. Its interval theorem has no full Lean proof in this collection.

For [Shorter lists](shortened-transport/), keep all TeX sources together and use the [three-pass build instructions](shortened-transport/README.md#reproduce-the-checks). This paper postdates the snapshot in the Lean proofs table. Its interval theorem has no full Lean proof in this collection.

Run the following in each of [conditional-columns](conditional-columns/), [vector-moments](vector-moments/), [mixed-moments](mixed-moments/), [predictable-columns](predictable-columns/), [conditional-splitting](conditional-splitting/), [double-compression](double-compression/), [histogram-pricing](histogram-pricing/), [paired-quadratic-lifts](paired-quadratic-lifts/), [symmetric-quadratic-lift](symmetric-quadratic-lift/), [multiscale-restriction](multiscale-restriction/), [higher-arity-interpolation](higher-arity-interpolation/), [replica-permutation](replica-permutation/), [coupled-skipping](coupled-skipping/), [tower-interpolation](tower-interpolation/), [two-regime-tower](two-regime-tower/), [slope-memory-tower](slope-memory-tower/), [premarked-tower](premarked-tower/), [tier-six-lifts](tier-six-lifts/), [tier-four-lifts](tier-four-lifts/), [higher-k-lifts](higher-k-lifts/), [repeated-smoothing](repeated-smoothing/), [five-terms](five-terms/), [periodic-lifts](periodic-lifts/), [cubic-bsg](cubic-bsg/) and [half-circle](half-circle/) with pdfLaTeX (or Tectonic for `replica-permutation`, `coupled-skipping`, `two-regime-tower`, `slope-memory-tower`, `premarked-tower`, `tier-six-lifts`, `tier-four-lifts` and `higher-k-lifts`) and Latin Modern fonts.

```sh
pdflatex -no-shell-escape -halt-on-error main.tex
pdflatex -no-shell-escape -halt-on-error main.tex
pdflatex -no-shell-escape -halt-on-error main.tex
```

The result is `main.pdf` (in `tier-six-lifts/`, compile `tier-six-lifts.tex` in place of `main.tex`, producing `tier-six-lifts.pdf`). The bibliography is embedded in each source. The distributed PDFs have names matching their directories.
