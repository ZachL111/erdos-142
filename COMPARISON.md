# Comparing bounds for the interval problem

[Research collection](README.md) | [Recalculate the table](coefficients.py) | [Numerical output](coefficients.txt)

The reference is Alexander Stephen Donahue's [Erdos 142 literature and attribution audit, edition 1.3.0](https://github.com/0thernes/erdos-142-state-of-the-frontier/blob/097e3a6b6105de1cc937644c0be2fc26089846d2/Literature.md), dated 12 December 2026. The commit is fixed so that later changes in either project can be tracked. These comparisons refer to the stated bounds at that revision. They do not establish worldwide priority or certify every external proof.

## Upper bound for three terms

The [reference table](https://github.com/0thernes/erdos-142-state-of-the-frontier/blob/097e3a6b6105de1cc937644c0be2fc26089846d2/Literature.md#L17-L39) cites [Raghavan, version 3, Theorem 1.4](https://arxiv.org/pdf/2603.27045v3#page=2) for the rate

$$
r_3(N)/N\le \exp\left(-c(\log N/\log\log N)^{1/6}\right).
$$

[Weighted sampling, Theorem 1.1](recorded-products/recorded-products.pdf) gives, for each fixed $0<\beta<1000/3637=1/3.637$,

$$
r_3(N)/N\le \exp\left(-c_\beta(\log N)^\beta\right).
$$

The threshold exceeds the [previous threshold](https://github.com/ZachL111/erdos-142/tree/9b10397d1bfdf0bd568a92469cd207141466289d/projected-sums) $1000/3657=1/3.657$ by $20000/13300509$. The denominator decreases by $1/50$. The new range includes $1000/3657$ itself. The endpoint $1000/3637$ remains open. The comparison concerns fixed powers for sufficiently large $N$ and gives no effective crossover.

[Projected sums, Theorem 1.1](projected-sums/projected-sums.pdf) reached every fixed exponent below $1000/3657$. That threshold exceeds $500/1851$ by $2500/752123$.

[Shorter lists, Theorem 1.1](shortened-transport/shortened-transport.pdf) reached every fixed exponent below $500/1851$. That threshold exceeds $10000/37109$ by $44500/68688759$.

[Conditional columns, Theorem 1.1](conditional-columns/conditional-columns.pdf) reached every fixed exponent below $10000/37109$. That threshold exceeds $125/464$ by $1375/17218576$.

[Donahue's independent interpolation argument](https://github.com/0thernes/erdos-142-atlas/tree/d650fc03fd1826d69f68dd76736cfc3a1ebcbda3/lab/five_fronts/matching) gives a conditional threshold of $500000/1856413$ from two estimates based on Predictable columns. His two-point test gives an upper limit of $1168141/4336282$ for that formulation. The four estimates in Vector moments exceed that value.

The [vector moments paper](https://github.com/ZachL111/erdos-142/tree/0db5a7a6746c930242b1b10e13adc8d1f0c8e784/vector-moments) reached every fixed exponent below $125/464=1/3.712$. Conditional columns strengthens its list estimates by recording unordered translates, conditioning the low moment bound, and using a common order for predictions at fourteen scales.

The [mixed moments paper](https://github.com/ZachL111/erdos-142/tree/e17dfad0403a4ed5328a4df5310d5992dd9a7b61/mixed-moments) reached every fixed exponent below $80/297=1/3.7125$. Vector moments refines the projection estimate and gives a gain for predictable letters that are skipped in the high moment.

The [predictable columns paper](https://github.com/ZachL111/erdos-142/tree/d747596743effbbdb96fe55858a8ac78c483f1c5/predictable-columns) reached every fixed exponent below $20000/74257=1/3.71285$. The mixed moments paper strengthens its column count and adds a moment comparison and a simultaneous estimate for large alphabets.

The [conditional splitting paper](https://github.com/ZachL111/erdos-142/tree/48b4ffe977df28ed78994cf3446ebf80616f2590/conditional-splitting) reached every fixed exponent below $625/2321=1/3.7136$. Predictable columns uses the same tensor estimate and accounts for the column sizes in all three terms of the matrix decomposition.

The [double compression paper](https://github.com/ZachL111/erdos-142/tree/589b2c1548f4035652ae215093d342838e8e9755/double-compression) reached every fixed exponent below $5000/18569=1/3.7138$, including $7/26$ itself. Conditional splitting improves the estimate on the complementary directions of the sampled projection in that proof.

The [histogram entropy paper](https://github.com/ZachL111/erdos-142/tree/823c56d5de28153ab8dc813c07c03df639fd0345/histogram-pricing) reached every fixed exponent below $7/26$. Theorem 1.2 there controls the price of a deterministic partition using the histogram at the original sample size. Double compression uses this estimate with a stronger bound on the physical list price.

The [multiscale restriction paper](https://github.com/ZachL111/erdos-142/tree/27b3d243140ec8ea85647268c3bcb3b522ce7d7e/multiscale-restriction) reached every fixed exponent below $1/3.7227$. Its [certificate](multiscale-restriction/verification.txt) uses $\lambda_2<1$ throughout. The preceding [higher-arity interpolation paper](https://github.com/ZachL111/erdos-142/tree/b5f5c20170e9bc4349da66511e1798d161225dd7/higher-arity-interpolation) reached every exponent below $1/3.73183$, with a second choice of parameters for $1/3.73186$.

[Replica-permutation shuffling and coupled skipping, Theorem 1.1](replica-permutation/replica-permutation.pdf) gives, for each fixed $0<\epsilon<1/3.7338$,

$$
r_3(N)/N\le \exp\left(-c_\epsilon(\log N)^{1/3.7338-\epsilon}\right).
$$

Note that $1/3.7338 \approx 0.2678237 > 1/3.7351 > 1/4 > 1/6$. A companion parameter tuple in Section 6 gives every exponent below $1/3.7339$ under standard contact constants ($c_0 = 2.000001$, $c_1 = 10^7$, $t_{\mathrm{bdd}} = 1.00001$), and Theorem 1.2 / Theorem 6.2 extends the exact $12/7$ physical list-price bound from $u = 1$ ($\rho = 0$) to all $u \le 36/35$ ($\rho \in [0, 1/5]$) with zero histogram weight. This comparison is asymptotic. The manuscript neither reaches the endpoint $1/3.7338$ nor specifies an effective finite crossover.

[Multi-slot shuffling and coupled skipping, Theorem 1.1](coupled-skipping/coupled-skipping.pdf) gives, for each fixed $0<\epsilon<1/3.7351$,

$$
r_3(N)/N\le \exp\left(-c_\epsilon(\log N)^{1/3.7351-\epsilon}\right).
$$

Note that $1/3.7351 \approx 0.2677304 > 1/4 > 1/6$. A companion parameter tuple in Section 6 gives every exponent below $1/3.7352$ with minimum rational margin exceeding $10^{-4}$ across all high, skipping, and low objective checks, and Theorem 6.2 proves the exact $12/7$ physical list-price bound at entropy coefficient $2$. This comparison is asymptotic. The manuscript neither reaches the endpoint $1/3.7351$ nor specifies an effective finite crossover.

[Repeated smoothing, Theorem 1](repeated-smoothing/repeated-smoothing.pdf) gives, for each fixed $0<\epsilon<1/4$,

$$
r_3(N)/N\le \exp\left(-c_\epsilon(\log N)^{1/4-\epsilon}\right).
$$

For $\epsilon<1/12$, the power here is strictly greater than $1/6$. This comparison is asymptotic. The manuscript neither reaches the endpoint $1/4$ nor specifies an effective finite crossover. Its almost-periodicity argument in Lemma 5 uses differences of shifts. That distinction matters for the [single-shift issue](https://github.com/0thernes/erdos-142-state-of-the-frontier/blob/097e3a6b6105de1cc937644c0be2fc26089846d2/Literature.md#L31-L35) raised in the audit. The comparison takes the cited sixth-root conclusion at face value.

[A logarithmic saving](rank-saving/manuscript.md) gives a separate proof with $(\log N)^{1/6}$ in the exponent. It uses differences of shifts in A3 and weighted localization in A5. The note credits related work in B. C. Kiral's [withdrawn preprint](https://doi.org/10.5281/zenodo.24643030).

The all-length manuscripts listed in the audit use length-dependent exponents. We make no general comparison with an unspecified exponent. This repository makes no claim of a new upper bound for the interval extremum at lengths four and above.

## Lower bounds in common units

Write $L=\log_2 N$ and compare estimates of the form

$$
r_k(N)\ge N\,2^{-(C+o(1))L^\beta}.
$$

At a given power $\beta$, a smaller coefficient $C$ gives a stronger asymptotic lower bound. The equivalent natural-log coefficient is $C(\ln 2)^{1-\beta}$. The percentages in the script refer to the coefficient. They do not measure the change in cardinality at any specified $N$.

| Length | Power | Reference | This collection |
|---:|---:|---:|---:|
| 3 | 1/2 | 2.5053670797 | **2.5053318843** |
| 4 | 1/2 | 2.5053670797 | **2.5053318843** |
| 5 | 1/3 | 5.4195969293 | **5.0145544162** |
| 6 | 1/3 | 5.4195969293 | **5.0145544162** |
| 7 | 1/3 | 5.1637126353 | **3.8877684548** |
| 8 | 1/3 | 5.0446516807 | **3.2872547607** |
| 9 | 1/4 | 9.7483214266 | **8.3622849327** |
| 10 | 1/4 | 9.7295132906 | **7.9655842992** |
| 11 | 1/4 | 9.6346953402 | **7.4642802731** |
| 12 | 1/4 | 9.5739586280 | **7.4004692924** |
| 13 | 1/4 | 9.4906486014 | **6.6794825554** |
| 14 | 1/4 | 9.4518222550 | **6.0368117378** |
| 15 | 1/4 | 9.4258007087 | **5.5946187981** |
| 16 | 1/4 | 9.1531625063 | **5.3340657204** |

### Three and four terms

[Interpolation in the two-regime torus tower](tower-interpolation/tower-interpolation.pdf) gives the coefficient in the table, rounded to ten decimal places. Its threshold $\sqrt{8\log_2(1/0.580518528100)}$ lies strictly between $2.505331884336506$ and $2.505331884336507$. The corresponding natural-log threshold lies between $2.085825612784762$ and $2.085825612784763$. Length four uses the same construction by inclusion.

In his studies of 17 December 2026 at revision `d5b69586`, Alexander Stephen Donahue retains two positive terms in the original comparison. His [fixed-profile calculation](https://github.com/0thernes/erdos-142-behrend-4c-record-v3/blob/d5b695867cf365f88a5de291e002a742bf8f0b40/studies/two-regime/transfer/Retained.tex) gives rate $0.580518527940$ and his [joint calculation](https://github.com/0thernes/erdos-142-behrend-4c-record-v3/blob/d5b695867cf365f88a5de291e002a742bf8f0b40/studies/two-regime/rates/Joint.tex) gives $0.580518528000$. Both label the integer conclusions conditional. The new rate exceeds the latter by $10^{-10}$, using the original profile. For the abstract capped model in the joint study, Theorem 7.1 sharpens $17/25$ to $(425+\sqrt{152425})/1200$ and determines the rate for every upper density of free levels. This restriction concerns the model alone.

The earlier [two-regime split-class signed-displacement torus tower paper](two-regime-tower/two-regime-tower.pdf) proves the bound with any fixed binary coefficient strictly above $\sqrt{8\log_2(1/0.58051852769)} < 2.505331885964 < 2.505331886$ ($C_{\mathrm{nat}} < 2.085825615$), breaking below $2.505331890$ and surpassing the 2D continuum ceiling ($\approx 0.5805185260$) of our earlier [linear-slope memory tower paper](slope-memory-tower/slope-memory-tower.pdf) ($\lambda = 0.580518525$, $C_{4c} < 2.505331897$) via parent-class splitting (eliminating the $4 d_0$ tax on unmarked parents), a two-regime marked tent law with phase transition at $t_* = 7T/24$, a 47-tier dual-phase pre-marked ladder at $n = 98{,}304$, and a cubic concave slope envelope with unified quartic/quintic curvature terms and minimax quadratic proxy. In addition to improving on our earlier [linear-slope memory tower paper](slope-memory-tower/slope-memory-tower.pdf), [pre-marked sigma-asymmetric torus tower paper](premarked-tower/premarked-tower.pdf) ($\lambda = 0.580518489$, $C_{4c} < 2.505332040$), [signed displacement paper](signed-tower/manuscript.md) ($\lambda = 0.580517$, $C_{4c} < 2.505337948$), and the pinned 12 December 2026 benchmark ($0.58050965794$, the lower end of the [volume enclosure](https://github.com/0thernes/erdos-142-atlas/blob/58561c07aa30982ed1fe9545a3eb8e961358403e/lab/tower_envelope/Envelope.tex)), it improves on Donahue's 16 December 2026 nonzero-marked-memory record ($\lambda = 0.580518449$, $C_{4c} < 2.505332199$) by $+7.869\times 10^{-8}$ in $\lambda$ and clears its 2D $(x, h)$ continuum eigenvalue ceiling ($\approx 0.5805184508$) by $+7.689\times 10^{-8}$. This is a comparison of constructions and has no implication for the maximum possible size of arbitrary progression-free sets. Both four-term entries follow by inclusion from the corresponding three-term estimates.

### Five through seven terms

[Paired quadratic lifts, Theorem 1](paired-quadratic-lifts/paired-quadratic-lifts.pdf) improves on the earlier bounds in this collection that also appear in [Donahue's Tier-3 formalization, revision 0df0e4f](https://github.com/0thernes/erdos-142-tier3-periodic-lifts-lean4/tree/0df0e4f278de3614185206f65cee0f65e7b2d514). The reference column above retains the historical benchmarks. At a fixed linear density and terminal exponent the comparison reduces to the quadratic density per digit.

| Length | Previous density | Paired density | Previous coefficient | New coefficient |
|---|---|---|---|---|
| 5, 6 | $1/4$ | $\sqrt{1955/31104}$ | $>5.017960740517$ | $<5.014554416209$ |
| 7 | $23/90$ | $\sqrt{11/168}$ | $>3.888986097094$ | $<3.887768454798$ |

The previous inputs come from [Five terms](five-terms/five-terms.pdf) and [Periodic components](periodic-lifts/periodic-lifts.pdf). See the [rational enclosures](paired-quadratic-lifts/verification.txt) for both sides of each comparison. The five-term result implies the six-term result by inclusion. The eight-term coefficient remains unchanged in this paper.

#### Earlier five-term comparison

The [two-thirds alphabet](five-terms/five-terms.pdf) uses a real-valued weight and a narrow interval for the sum of the weights. The five-term benchmark is [Donahue's constant-weight construction](https://github.com/0thernes/erdos-142-atlas/blob/58561c07aa30982ed1fe9545a3eb8e961358403e/lab/scale_stability/FiveTerms.tex). The respective limiting alphabet densities are $2/3$ and $3/5$. The exact binary coefficients are $6(\log_2(3/2))^{1/3}$ and $6(\log_2(5/3))^{1/3}$. Each five-term bound applies at length six as well.

### Eight terms

[A symmetric quadratic lift, Theorem 1](symmetric-quadratic-lift/symmetric-quadratic-lift.pdf) keeps the linear density $3/4$ and terminal exponent $1/2$ from [Periodic components, Table 1](periodic-lifts/periodic-lifts.pdf). The same earlier bound appears in [Donahue's Tier-3 verification at 0df0e4f](https://github.com/0thernes/erdos-142-tier3-periodic-lifts-lean4/tree/0df0e4f278de3614185206f65cee0f65e7b2d514). Use $B=100000000040000000004$ and $\delta=\log_2(1+10^{-93})/B$. The previous and new coefficients are

$$
C_0=3(2\log_2(4/3)\log_2 3)^{1/3},\qquad
C=3(2\log_2(4/3)(\log_2 3-\delta))^{1/3}.
$$

The [rational enclosures](symmetric-quadratic-lift/verification.txt) give $9.9739607663\cdot10^{-114}<C_0-C<9.9739607664\cdot10^{-114}$. The displayed table rounds away this difference.

### Reference values for seven through sixty-four terms

The remaining reference entries for $k \le 16$ come from the [audit table](https://github.com/0thernes/erdos-142-state-of-the-frontier/blob/097e3a6b6105de1cc937644c0be2fc26089846d2/Literature.md#L119-L138) and the [digit-lift paper](https://github.com/0thernes/erdos-142-atlas/blob/58561c07aa30982ed1fe9545a3eb8e961358403e/lab/p11_staircase/paper.tex). With $n=\lceil\log_2 k\rceil$ and stage densities $\rho_j$, their numerical expression is

$$
C=n\left(2^{n-1}\prod_{j=1}^{n-1}\log_2(1/\rho_j)\right)^{1/n}.
$$

In [Periodic components, Theorem 1](periodic-lifts/periodic-lifts.pdf), [Tier-4 lifts, Theorem 1.1](tier-four-lifts/tier-four-lifts.pdf), [Higher-k lifts, Theorem 1.1](higher-k-lifts/higher-k-lifts.pdf), and [Tier-6 lifts, Theorem 1.1](tier-six-lifts/tier-six-lifts.pdf), the expression inside the root also contains a factor $\gamma$ accounting for a sparse set at the final degree. Relative to the pinned 12 December 2026 table, the collection now achieves reductions of 34.84% at eight terms, 14.22% at nine, 18.13% at ten, 22.53% at eleven, 22.70% at twelve, 29.62% at thirteen, 36.13% at fourteen, 40.65% at fifteen, and **41.72% at sixteen** ($C_{16} < 5.334066$). Together, [Tier-4 lifts](tier-four-lifts/tier-four-lifts.pdf) ($k = 9, \dots, 13$, including $C_9 < 8.362285$, $C_{10} < 7.965585$, $C_{11} < 7.464281$, $C_{12} < 7.400470$, and $C_{13} < 6.679483$), [Higher-k lifts](higher-k-lifts/higher-k-lifts.pdf) ($k = 14, \dots, 32$, including all 16 Tier-5 lengths down to $C_{26} < 9.643014$, $C_{31} < 9.292149$, and $C_{32} < 9.098392$, $54.51\%$ below O'Bryant's $20.000000$), and [Tier-6 lifts](tier-six-lifts/tier-six-lifts.pdf) (all 32 Tier-6 lengths $k = 33, \dots, 64$, lowering $C_{33}$ from $21.090997$ to $18.939776$, lowering $C_{44}$ from $19.975909$ to $17.520059$, breaking below $15.0$ at $k = 58$ with $C_{58} < 14.931593$, and reaching $C_{64} < 14.373336$, which is $-1.766122$ below Donahue's $16.139458$ and $57.65\%$ below O'Bryant's $6 \cdot 2^{5/2} \approx 33.941125$) certify strict improvements over Donahue's 16 December 2026 `erdos-142-cyclotomic-spectral-cascade`, period-exclusion, and `vandermonde_tier6` preprints across all 56 lengths $k = 9, \dots, 64$ (with Tier-6 margins between $-1.620334$ and $-2.455850$ full units), extending the certified lower-bound sweep from 30/30 ($k = 3, \dots, 32$) to **62/62 ($k = 3, \dots, 64$)**. See the zero-float verifiers ([tier-four-lifts/verify.py](tier-four-lifts/verify.py), [higher-k-lifts/verify.py](higher-k-lifts/verify.py), [tier-six-lifts/verify.py](tier-six-lifts/verify.py)), the full 32-row Tier-6 table in [tier-six-lifts/README.md](tier-six-lifts/README.md), and the choice-free Lean 4 checks ([tier-four-lifts/lean/README.md](tier-four-lifts/lean/README.md), [higher-k-lifts/lean/README.md](higher-k-lifts/lean/README.md), [tier-six-lifts/lean/README.md](tier-six-lifts/lean/README.md)) for the exact certifications.

The [script](coefficients.py) takes the exact rational factors and block lengths defining the densities across all 62 lengths $k = 3, \dots, 64$ and evaluates this expression at high precision (recorded in [coefficients.txt](coefficients.txt)). The [general Rankin manuscript](rankin-constants/manuscript.md) bounds growth with $k$ and does not assign practical numerical constants to individual small lengths.

## Period-six lifts

The [period-six paper](period-six-lifts/period-six-lifts.pdf) uses binary logarithms and $n=\lceil\log_2 k\rceil$. A smaller coefficient in the loss $C_k(\log_2 N)^{1/n}$ gives a larger asymptotic lower bound at fixed length. At $k=64$ the new coefficient is below 14.371019593 and the reference coefficient exceeds 14.371652500.

Section 5 starts with [Donahue's five lift parameters at revision 7a72d785](https://github.com/0thernes/erdos-142-battlespace-campaign-v67/blob/7a72d7859c03cd3903e19af727a130c497574a74/CampaignV67/RankinM14AndTier7M40.lean#L93-L110). The reference uses $2^{-d}$ for further lift degrees. It shares the terminal inputs at 62 through 64 and subsequently uses $1/2$ at powers of two and $1$ elsewhere. Beyond 128 this is our extrapolation. The [exact sweep](period-six-lifts/verify.py) compares 963 lengths with that one rule. It does not establish priority over all other constructions. Earlier tables retain their original dates and parameters.

## What remains open

A solution requires an independently specified, eventually positive $f_k(N)$ with $r_k(N)/f_k(N)\to1$ for every fixed $k\ge3$. A proposed formula $f_k(N)=N2^{-g_k(N)}$ requires $\log_2(N/r_k(N))=g_k(N)+o(1)$. Current upper and lower estimates do not even put the three-term loss at one common power of the logarithm.

The interval question is distinct from comparisons concerning finite fields, exact finite optima, covering colorings, and variants of other Erdos problems. Those entries in the reference repository are outside the table.
