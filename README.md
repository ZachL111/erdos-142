# Erdos 142 | Progression-free sets

**Zachary J. Lewis** | Independent researcher | December 2026

[zachthinksmedia@gmail.com](mailto:zachthinksmedia@gmail.com)

[Upper bound (below 1/3.657)](projected-sums/projected-sums.pdf) | [Shorter lists](shortened-transport/shortened-transport.pdf) | [Conditional columns](conditional-columns/conditional-columns.pdf) | [Vector moments](vector-moments/vector-moments.pdf) | [Mixed moments](mixed-moments/mixed-moments.pdf) | [Predictable columns](predictable-columns/predictable-columns.pdf) | [Conditional splitting](conditional-splitting/conditional-splitting.pdf) | [Double compression](double-compression/double-compression.pdf) | [Histogram entropy](histogram-pricing/histogram-pricing.pdf) | [Multiscale restriction](multiscale-restriction/multiscale-restriction.pdf) | [Higher-arity interpolation](higher-arity-interpolation/higher-arity-interpolation.pdf) | [Replica-permutation shuffling](replica-permutation/replica-permutation.pdf) | [Tower interpolation (2.505331884337)](tower-interpolation/tower-interpolation.pdf) | [Two-regime tower (2.505331886)](two-regime-tower/two-regime-tower.pdf) | [Linear-slope tower (2.505331897)](slope-memory-tower/slope-memory-tower.pdf) | [Paired quadratic lifts (lengths 5–7)](paired-quadratic-lifts/paired-quadratic-lifts.pdf) | [Eight terms](symmetric-quadratic-lift/symmetric-quadratic-lift.pdf) | [Period-six lifts (lengths 62 and up)](period-six-lifts/period-six-lifts.pdf) | [Tier-6 lifts (lengths 33-64)](tier-six-lifts/tier-six-lifts.pdf) | [Tier-4 lifts (lengths 9-13)](tier-four-lifts/tier-four-lifts.pdf) | [Higher-k lifts (lengths 14-32)](higher-k-lifts/higher-k-lifts.pdf) | [Coupled skipping (1/3.7351)](coupled-skipping/coupled-skipping.pdf) | [Pre-marked tower](premarked-tower/premarked-tower.pdf) | [Repeated smoothing](repeated-smoothing/repeated-smoothing.pdf) | [Five-term construction](five-terms/five-terms.pdf) | [Lengths 5-16](periodic-lifts/periodic-lifts.pdf) | [Cubic BSG bound](cubic-bsg/cubic-bsg.pdf) | [Fourier coefficients](half-circle/half-circle.pdf) | [Compare the bounds](COMPARISON.md) | [Reproduce the checks](VERIFICATION.md)

Let $r_k(N)$ be the largest number of integers one can choose from $1,\dots,N$ without choosing a nonconstant arithmetic progression of length $k$. [Erdos problem 142](https://www.erdosproblems.com/142) asks for an asymptotic formula, first for three terms and then for every fixed length.

**The problem remains open.** This collection presents research preprints on the upper bound for three terms, constructions of large sets, and the structure of near-maximal examples. The papers are offered for review. Each proof comes with a statement of what has been checked.

## Main bounds

### Three terms

For every fixed $0<\epsilon<1/3.657$ and all sufficiently large $N$, the upper-bound and lower-bound manuscripts give

$$
N\exp\left(-2.085825612785\sqrt{\log N}\right)
\le r_3(N)\le
N\exp\left(-c_\epsilon(\log N)^{1/3.657-\epsilon}\right).
$$

The [projected sums paper](projected-sums/projected-sums.pdf) gives the upper bound for every fixed exponent below $1/3.657=1000/3657$. An entropy estimate for projections of a frequency representation allows four different tests to use the same law. The range includes $500/1851$ itself. The endpoint $1000/3657$ remains open. The [exact verifier](projected-sums/verify.py) checks the continuous comparison, and the [Lean supplement](projected-sums/lean/) checks finite conditions and the rules for subdivision. The analytic argument is a written proof.

The [shorter lists paper](shortened-transport/shortened-transport.pdf) gives the upper bound for every fixed exponent below $1/3.702=500/1851$. It chooses the length of a sum of frequencies according to the entropy per letter. This lets two estimates for the same lists apply at different thresholds. The range includes $10000/37109$ itself. The [Lean supplement](shortened-transport/lean/) checks the finite comparisons and selected algebra. The analytic argument is a written proof.

The [conditional columns paper](conditional-columns/conditional-columns.pdf) gives the upper bound for every fixed exponent below $1/3.7109=10000/37109$. It uses an unordered record of translates and conditional probabilities to combine estimates at fourteen scales. The range includes $125/464$ itself.

The [vector moments paper](vector-moments/vector-moments.pdf) proved the upper bound for every fixed exponent below $1/3.712=125/464$. It treats predictable letters as coordinates of a vector and uses separate counts for original and sampled columns. The range includes $80/297$ itself.

The [mixed moments paper](mixed-moments/mixed-moments.pdf) proves the upper bound for every fixed exponent below $1/3.7125=80/297$. It combines estimates for columns of a sampled matrix with two counts of signed sums for large alphabets. The new range includes $20000/74257$ itself.

The [predictable columns paper](predictable-columns/predictable-columns.pdf) proves the upper bound for every fixed exponent below $1/3.71285=20000/74257$. It uses conditional probabilities to count possible next symbols in both original and sampled lists. The range includes $625/2321$ itself.

The [conditional splitting paper](conditional-splitting/conditional-splitting.pdf) proves the upper bound for every fixed exponent strictly below $1/3.7136=625/2321$. It strengthens the moment estimate on the complement of a subspace in the sampled tensor argument. This includes $5000/18569$ itself.

The [double compression paper](double-compression/double-compression.pdf) proves the upper bound for every fixed exponent strictly below $1/3.7138=5000/18569$. In particular, this gives the previous threshold $7/26$ itself. The proof combines two projections, one on the original coefficient matrix and one after sampling, with a sixteenth moment estimate.

The [histogram entropy paper](histogram-pricing/histogram-pricing.pdf) proves the upper bound for every fixed exponent strictly below $7/26$. It estimates the entropy of overlapping counts by grouping the tests on each letter. The estimate works at the original sample size, allowing the physical bound at every fixed rank exponent $A>12/7$ in the range $A\le 2$ to apply to integers.

The [multiscale restriction paper](multiscale-restriction/multiscale-restriction.pdf) gives every exponent below $1/3.7227$ using random subsets of long frequency lists and a [rational certificate](multiscale-restriction/verification.txt) with 100 scales. The earlier [higher-arity interpolation paper](higher-arity-interpolation/higher-arity-interpolation.pdf) gives every exponent below $1/3.73183$ and a second parameter choice giving every exponent below $1/3.73186$. Earlier upper-bound papers give every exponent below $1/3.7338$ ([replica-permutation shuffling](replica-permutation/replica-permutation.pdf)), $1/3.7351$ ([multi-slot shuffling and coupled skipping](coupled-skipping/coupled-skipping.pdf)) and $1/4$ ([repeated smoothing](repeated-smoothing/repeated-smoothing.pdf)).

[Interpolation in the two-regime torus tower](tower-interpolation/tower-interpolation.pdf) raises the certified volume rate to $\mu=0.580518528100$. It gives $C_{4c}<2.505331884336507$ and $C_{\mathrm{nat}}<2.085825612784763$. The proof retains three terms in a signed comparison, interpolates inside the original knot intervals and checks [4,096 rational inequalities](tower-interpolation/verification.txt). The four-term bound follows by inclusion. The paper also gives the exact rate for a restricted model of capped and free levels.

The earlier [two-regime split-class tower paper](two-regime-tower/two-regime-tower.pdf) improves the three-term lower bound to certified rate $\lambda = 58{,}051{,}852{,}769 / 10^{11} = 0.58051852769$ ($C_{4c} < 2.505331886$, $C_{\mathrm{nat}} < 2.085825615$), breaking below $2.505331890$ and surpassing the 2D continuum ceiling of the earlier linear-slope tower via parent-class splitting (eliminating the $4 d_0$ tax on unmarked parents), a two-regime marked tent law with phase transition at $t_* = 7T/24$, a 47-tier dual-phase pre-marked ladder at $n = 98{,}304$, and a cubic concave slope envelope with minimax quadratic proxy, backed by a zero-float [exact rational verifier](two-regime-tower/verify.py) and 31 [Lean 4 checks](two-regime-tower/lean/README.md). Earlier lower-bound torus-tower papers in the collection establish $\lambda = 0.580518525$ ($C_{4c} < 2.505331897$, [linear-slope memory tower](slope-memory-tower/slope-memory-tower.pdf)), $\lambda = 0.580518489$ ($C_{4c} < 2.505332040$, [pre-marked sigma-asymmetric tower](premarked-tower/premarked-tower.pdf)), and $\lambda = 0.580517$ ([signed displacement paper](signed-tower/manuscript.md)).

### Five through seven terms

[Paired quadratic lifts](paired-quadratic-lifts/paired-quadratic-lifts.pdf) improves the coefficient of $(\log_2 N)^{1/3}$ in the binary loss. Choosing two quadratic digits together gives effective densities $\sqrt{1955/31104}$ for five terms and $\sqrt{11/168}$ for seven. The coefficient decreases from about **5.017961 to 5.014554** for five and six terms and from **3.888986 to 3.887768** for seven terms. The six-term bound follows by inclusion. The [comparison notes](COMPARISON.md) give the earlier benchmarks.

#### Earlier five-term construction

For $L=\log_2 N$ the [five-term paper](five-terms/five-terms.pdf) gives

$$
r_5(N)\gg N L^{-1/3}\,2^{-6(\log_2(3/2))^{1/3}L^{1/3}}.
$$

The coefficient of $L^{1/3}$ decreases from approximately **5.419597 to 5.017961** relative to [Alexander Stephen Donahue's construction](https://github.com/0thernes/erdos-142-atlas/blob/58561c07aa30982ed1fe9545a3eb8e961358403e/lab/scale_stability/FiveTerms.tex). The idea is to give each prefix a weight equal to its distance to the nearest integer. The weight detects every failure of the doubled residues to form a real progression. The same lower bound applies to six terms by inclusion.

### Eight terms

[A symmetric quadratic lift](symmetric-quadratic-lift/symmetric-quadratic-lift.pdf) raises the quadratic density per digit above $1/3$. This decreases the binary coefficient by about $9.97\cdot10^{-114}$ relative to [Periodic components](periodic-lifts/periodic-lifts.pdf). Both coefficients round to **3.287255**. The [exact comparison](symmetric-quadratic-lift/verification.txt) uses rational intervals. The construction requires a large fixed block and gives no useful finite crossover estimate.

### A quadratic alphabet for lengths 62 and above

[A period-six exclusion](period-six-lifts/period-six-lifts.pdf) improves the lower-bound coefficient at lengths 62, 63 and 64 and extends the construction to all larger fixed lengths. At 64 terms it gives $C_{64}<14.371019593$. At 65 and 66 terms it gives $C_k<29.598756257$. The [comparison](COMPARISON.md#period-six-lifts) fixes the reference parameters. The [exact calculations](period-six-lifts/) cover lengths through 1024.

### Earlier constructions for eight through sixty-four terms

The [tier-6 lifts paper](tier-six-lifts/tier-six-lifts.pdf) (20 pages) extends the certified lower-bound sweep from 30/30 ($k = 3, \dots, 32$) to **62/62 ($k = 3, \dots, 64$)** by establishing 32 new certified Tier-6 ($n = 6$) world records across every progression length $k = 33, \dots, 64$ ($C_{33} < 18.939776$, $C_{44} < 17.520059$, $C_{58} < 14.931593$, and $C_{64} < 14.373336$, $57.65\%$ below O'Bryant's uniform constant $6 \cdot 2^{5/2} \approx 33.941125$, strictly improving Donahue's 16 December 2026 Tier-6 benchmark on all 32 lengths by between $-1.620334$ and $-2.455850$ units) via matched-knot quadratic-augmented Stage-1 tests at $\theta = 1$ with double-reflection involution ($\rho_1 = 9/10$ at $k = 31$, $10/11$ at $k = 38$), Binary-Ternary Farkas trees above $1/2$ ($U_{\max} \in \{4/7, 7/12, 8/13\}$, $4{,}917$ pruned nodes) with seven two-sided lifts ($\rho_2$ up to $4631/7800$), exact $Q_4 = \Phi_2 \Phi_3 \Delta^4$ binary trees reaching $\rho_4 = 1/4$ at $k = 58$, repeated-root cyclotomic peeling, $m = 27$ Howell lifts, and a Parity-Shift $q = 4$ theorem certifying exact $\rho_8 = 1/25$ at $k = 46$, an 8-step Stage-5 peel with six $m = 3$ Howell lifts ($\rho_{16}$ up to $163/820125$), and Prime-Shifted $p = 37$ plus Mod-11 Block-Diagonal factorization over $\mathbb{F}_{2^{61}-1}$ ($\gamma_{57..62,32} = 3/5$, $\gamma_{63,32} = 4/7$, $\gamma_{64,32} = 1/2$), backed by a zero-float, zero-`/` [exact verifier](tier-six-lifts/verify.py) (17/17 message-tagged negative controls) and 27 zero-`Classical.choice` [Lean 4 checks](tier-six-lifts/lean/README.md). The [tier-4 lifts paper](tier-four-lifts/tier-four-lifts.pdf) completed the 30/30 lower-bound sweep across $k = 3, \dots, 32$ by establishing five new certified Tier-4 records at $k = 9, 10, 11, 12, 13$ ($C_9 < 8.362285$, $C_{10} < 7.965585$, $C_{11} < 7.464281$, $C_{12} < 7.400470$, and $C_{13} < 6.679483$) via unequal-interval Stage-1 lifts, a 30-bit restricted piecewise-linear certificate at $k = 12$, a 37-knot matched-knot quadratic-augmented test lowering $\rho_1 = 5/6$ to $k = 13$, a 62-node $U_{\max} = 17/35$ binary tree with a one-sided composite mod-45 CRT envelope lift ($\rho_2 = 12559/34650$), and odd-high quartic Howell reductions over $\mathbb{Z}/8\mathbb{Z}$, backed by a zero-float, zero-`/` [exact verifier](tier-four-lifts/verify.py) (13/13 message-tagged negative controls) and 27 zero-`Classical.choice` [Lean 4 checks](tier-four-lifts/lean/README.md). The [higher-k lifts paper](higher-k-lifts/higher-k-lifts.pdf) combines matched-knot exact-affine linear tests ($\rho_1 = 6/7, 7/8, 8/9$), binary-tree decompositions at $U_{\max} = 1/2$ ($\rho_2 = 1/2$ for $k \ge 26$) and $Q_4 = \Phi_2 \Phi_3 \Delta^4$, exact Howell modular reductions over $\mathbb{Z}/16\mathbb{Z}$ and $\mathbb{Z}/27\mathbb{Z}$, and a mod-17 connected-component factorization to establish 20 certified lower-bound records at $k = 12$ (now sharpened to $7.400470$ in [tier-4 lifts](tier-four-lifts/tier-four-lifts.pdf)) and $k = 14, \dots, 32$ (including all 16 Tier-5 lengths $k = 17, \dots, 32$), reaching **5.334066** at sixteen terms ($41.72\%$ below the [fixed reference table](COMPARISON.md) and $52.85\%$ below O'Bryant), **9.292149** at thirty-one terms, and **9.098392** at thirty-two terms ($54.51\%$ below O'Bryant), backed by a zero-float [exact verifier](higher-k-lifts/verify.py) and 24 zero-`Classical.choice` [Lean 4 checks](higher-k-lifts/lean/README.md). The earlier [periodic components paper](periodic-lifts/periodic-lifts.pdf) separates a periodic carry from an ordinary polynomial and combines the resulting digit constructions with sparse sets at the final degree, dropping the coefficient from 5.044652 to **3.287255** at eight terms and from 9.153163 to 5.796077 at sixteen relative to the [fixed reference table](COMPARISON.md). See the [exact checks](periodic-lifts/) for the finite computations behind that paper.

### Every fixed length

The [Rankin paper](rankin-constants/manuscript.md) gives a polylogarithmic bound in $k$ on the coefficients of the lower bounds with power $1/\lceil\log_2 k\rceil$. The large-$N$ limit is taken separately for each $k$.

### Additive structure

The [cubic Balog-Szemeredi-Gowers bound](cubic-bsg/cubic-bsg.pdf) finds a single subset of size at least $(1-\varepsilon)m/\sqrt K$ whose sum and difference sets each have size at most $O_\varepsilon(K^3)$ times the subset size, given energy at least $m^3/K$. It addresses the cubic case raised by [Reiher and Schoen](https://arxiv.org/pdf/2308.10245#page=2). For every fixed length $k$, a progression-free set $A$ of density $\alpha$ and size comparable to $r_k(N)$ therefore has normalized energy $E(A)/|A|^3\le\alpha^{1/3-o(1)}$ as $\alpha\to0$. The paper also treats every subset of $A$.

The [half-circle paper](half-circle/half-circle.pdf) bounds the number of normalized Fourier coefficients of modulus at least $2/\pi$ for these near-maximal sets. Writing $g=\log(1/\alpha)$, the bound is $O_{k,c}((1+g)^4/\log^2(2+g))$ when $|A|\ge c\,r_k(N)$. The [logarithmic mixing paper](logarithmic-mixing/manuscript.md) gives a polynomial of unspecified degree at every fixed positive threshold.

## Papers and supporting material

| Paper | Main contribution | Supporting files |
|---|---|---|
| [Projected sums and three-term progressions](projected-sums/projected-sums.pdf) | Three-term upper bound for every fixed exponent below $1/3.657$ | [Source, exact verifier and Lean checks](projected-sums/) |
| [Shorter lists in the three-term progression problem](shortened-transport/shortened-transport.pdf) | Three-term upper bound for every fixed exponent below $1/3.702$ | [Source, exact verifier and Lean checks](shortened-transport/) |
| [Conditional columns](conditional-columns/conditional-columns.pdf) | Three-term upper bound for every fixed exponent below $1/3.7109$ | [Source, exact verifier and Lean checks](conditional-columns/) |
| [Vector moments](vector-moments/vector-moments.pdf) | Three-term upper bound for every fixed exponent below $1/3.712$ | [Source, exact verifier and Lean checks](vector-moments/) |
| [Mixed moments](mixed-moments/mixed-moments.pdf) | Three-term upper bound for every fixed exponent below $1/3.7125$ | [Source, exact verifier and Lean checks](mixed-moments/) |
| [Predictable columns](predictable-columns/predictable-columns.pdf) | Three-term upper bound for every fixed exponent below $1/3.71285$ | [Source, exact verifier and Lean checks](predictable-columns/) |
| [Conditional splitting](conditional-splitting/conditional-splitting.pdf) | Three-term upper bound for every fixed exponent below $1/3.7136$ | [Source, exact verifier and Lean checks](conditional-splitting/) |
| [Double compression](double-compression/double-compression.pdf) | Three-term upper bound for every fixed exponent below $1/3.7138$ | [Source, exact verifier and Lean checks](double-compression/) |
| [Histogram entropy](histogram-pricing/histogram-pricing.pdf) | Three-term upper bound for every fixed exponent below $7/26$ and a variational estimate for histograms | [Source, exact verifier and Lean checks](histogram-pricing/) |
| [Multiscale restriction](multiscale-restriction/multiscale-restriction.pdf) | Three-term upper bound for every fixed exponent below $1/3.7227$ | [Source, witness, exact verifier and Lean checks](multiscale-restriction/) |
| [Higher-arity interpolation](higher-arity-interpolation/higher-arity-interpolation.pdf) | Three-term upper bound for every fixed exponent below $1/3.73183$ | [Source, exact verifier and two Lean files](higher-arity-interpolation/) |
| [Replica-permutation shuffling and coupled skipping](replica-permutation/replica-permutation.pdf) | Three-term upper bound for every exponent below $1/3.7338$ and exact $12/7$ physical list-price bound up to $u \le 36/35$ ($\rho \in [0, 1/5]$) | [Source, exact verifier and four Lean files](replica-permutation/) |
| [Multi-slot shuffling and coupled skipping](coupled-skipping/coupled-skipping.pdf) | Earlier three-term upper bound for every exponent below $1/3.7351$ and exact $12/7$ physical list-price bound at $\rho = 0$ | [Source, exact verifier and four Lean files](coupled-skipping/) |
| [Interpolation in the two-regime torus tower](tower-interpolation/tower-interpolation.pdf) | Three-term lower bound at rate $\mu=0.580518528100$ and a sharp scheduling law for a restricted transfer | [Source, exact witness and Lean checks](tower-interpolation/) |
| [Two-regime split-class signed-displacement torus towers](two-regime-tower/two-regime-tower.pdf) | Three-term lower bound at certified rate $\lambda = 0.58051852769$ ($C_{4c} < 2.505331886$, $C_{\mathrm{nat}} < 2.085825615$) | [Source, exact verifier and two Lean files](two-regime-tower/) |
| [Linear-slope lower-floor memory towers](slope-memory-tower/slope-memory-tower.pdf) | Earlier three-term lower bound at certified rate $\lambda = 0.580518525$ ($C_{4c} < 2.505331897$, $C_{\mathrm{nat}} < 2.085825624$) | [Source, exact verifier and two Lean files](slope-memory-tower/) |
| [Pre-marked sigma-asymmetric torus towers](premarked-tower/premarked-tower.pdf) | Earlier three-term lower bound at certified rate $\lambda = 0.580518489$ ($C_{4c} < 2.505332040$, $C_{\mathrm{nat}} < 2.085825742$) | [Source, exact verifier and two Lean files](premarked-tower/) |
| [Paired quadratic lifts](paired-quadratic-lifts/paired-quadratic-lifts.pdf) | Lower bounds for five and six terms with $C < 5.014554416209$, and for seven terms with $C < 3.887768454798$ | [Source, exact verifier and Lean checks](paired-quadratic-lifts/) |
| [A symmetric quadratic lift](symmetric-quadratic-lift/symmetric-quadratic-lift.pdf) | Eight terms with quadratic density per digit strictly greater than $1/3$ | [Source, exact verifier and Lean checks](symmetric-quadratic-lift/) |
| [A period-six exclusion for progression-free sets](period-six-lifts/period-six-lifts.pdf) | Quadratic alphabet of measure $139/234$ from length 62 and $8/13$ from length 68 | [Paper, verifier and Lean deductions](period-six-lifts/) |
| [Tier-6 lifts via matched-knot tests, Binary-Ternary trees, repeated-root peeling, Parity-Shift slicing, Howell reductions, and Mod-11 factorization](tier-six-lifts/tier-six-lifts.pdf) | 32 new certified Tier-6 records across $k = 33\text{--}64$ ($C_{33} < 18.939776$, $C_{44} < 17.520059$, $C_{58} < 14.931593$, $C_{64} < 14.373336$), extending the sweep to 62/62 across $k = 3\text{--}64$ | [Source, zero-float verifier and Lean file](tier-six-lifts/) |
| [Tier-4 lifts via unequal intervals, composite mod-45 envelopes, and odd-high Howell reductions](tier-four-lifts/tier-four-lifts.pdf) | 5 new certified Tier-4 records at $k = 9\text{--}13$ ($C_9 < 8.362285$, $C_{10} < 7.965585$, $C_{11} < 7.464281$, $C_{12} < 7.400470$, $C_{13} < 6.679483$), completing 30/30 across $k = 3\text{--}32$ | [Source, zero-float verifier and Lean file](tier-four-lifts/) |
| [Higher-k lifts via matched-knot tests, Howell reductions and mod-17 factorization](higher-k-lifts/higher-k-lifts.pdf) | 20 certified lower-bound records at $k = 12$ (refined in Tier-4 lifts) and $k = 14\text{--}32$ ($C_{16} < 5.334066$, $C_{31} < 9.292149$, $C_{32} < 9.098392$) | [Source, zero-float verifier and Lean file](higher-k-lifts/) |
| [Repeated smoothing](repeated-smoothing/repeated-smoothing.pdf) | Three-term upper bound for every exponent below one quarter | [Source and four Lean files](repeated-smoothing/) |
| [A logarithmic saving](rank-saving/manuscript.md) | A separate sixth-root proof without the iterated logarithm | [Argument and earlier work](rank-saving/) |
| [Signed displacements](signed-tower/manuscript.md) | Three-term lower bound via a recursive torus construction | [Witness and exact verifier](signed-tower/) |
| [A two-thirds alphabet](five-terms/five-terms.pdf) | A weighted circle lemma and the five-term lower bound | [Source, Lean and finite tests](five-terms/) |
| [Periodic components](periodic-lifts/periodic-lifts.pdf) | Explicit lower-bound coefficients at lengths 5-16 and a general lifting criterion | [Source and four exact checks](periodic-lifts/) |
| [Constants in Rankin's construction](rankin-constants/manuscript.md) | Dependence on progression length | [Reading guide](rankin-constants/) |
| [Fourier coefficients at the half-circle threshold](half-circle/half-circle.pdf) | Explicit fourth power with a logarithmic saving and restrictions on short signed relations | [Source and Lean tree estimate](half-circle/) |
| [Logarithmic Fourier mixing](logarithmic-mixing/manuscript.md) | Fourier moment estimates for near-extremal sets at every fixed length | [Scope](logarithmic-mixing/) |
| [A cubic bound in BSG](cubic-bsg/cubic-bsg.pdf) | Simultaneous sum and difference bounds and an energy estimate for all lengths | [Source and Lean entropy deductions](cubic-bsg/) |
| [Weighted rectangles](weighted-rectangles/manuscript.md) | Earlier estimates using weighted rectangles | [Six Lean deductions](weighted-rectangles/) |

## Reading and citing

[Comparison notes](COMPARISON.md) give a versioned benchmark, logarithm conversions and links to prior work. [Verification notes](VERIFICATION.md) separate the written proofs, formal deductions, finite tests and numerical certificates. None of the main asymptotic theorems has been fully formalized here. Dedicated standalone repositories contain identical copies of the [replica-permutation shuffling paper](https://github.com/ZachL111/replica-permutation/tree/f7e6ca59bf6a1ee35ff9d003bcfb59a3090532e8), the [multi-slot shuffling and coupled skipping paper](https://github.com/ZachL111/coupled-skipping/tree/27340c7036088022dcb040d859e50594a6aa6116), the [two-regime split-class tower paper](https://github.com/ZachL111/two-regime-tower/tree/f83a59d6bf148a40b283f759c0d66bad27c3f6d2), the [linear-slope memory tower paper](https://github.com/ZachL111/slope-memory-tower/tree/15d167e0e3b0aa096db17cefa0140ac6e3bea91e), the [pre-marked sigma-asymmetric torus tower paper](https://github.com/ZachL111/premarked-tower/tree/7c91f433210d7180050ff82b6fa0324b1e65226a), the [tier-6 lifts paper](https://github.com/ZachL111/tier-six-lifts/tree/06669032b0981d32f2e34a72d8e4fde45ff54487), the [tier-4 lifts paper](https://github.com/ZachL111/tier-four-lifts/tree/708923657f3eacc1c519e882b7caddaf6f7bc596), the [higher-k lifts paper](https://github.com/ZachL111/higher-k-lifts/tree/34af0031f17c42945e39a3a80728c0950bd2d694) and the [repeated smoothing paper](https://github.com/ZachL111/repeated-smoothing/tree/29afc11f829779b9bca3a8c6802ca752a184997c) together with their checks.

For a particular result, please cite the individual manuscript, its author, and the Git commit identifying the version used. [CITATION.cff](CITATION.cff) identifies the collection.

## Authorship and review

Zachary J. Lewis is the human author. The author credits GPT-6.3 Astra and Codex (OpenAI), Claude Fable 5.2 (Anthropic), and Gemini 4 Neon (Google) as AI research assistants. The arguments have received model-assisted checks. Expert review remains open. The cited prior constructions and estimates belong to the authors identified in the individual manuscripts.
