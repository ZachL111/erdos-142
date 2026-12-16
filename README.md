# Erdős 142 · Progression-free sets

**Zachary J. Lewis** · Independent researcher · December 2026

[zachthinksmedia@gmail.com](mailto:zachthinksmedia@gmail.com)

[Upper bound (1/3.7351)](coupled-skipping/coupled-skipping.pdf) · [Linear-slope tower (2.505331897)](slope-memory-tower/slope-memory-tower.pdf) · [Higher-k lifts (lengths 12, 14–32)](higher-k-lifts/higher-k-lifts.pdf) · [Pre-marked tower](premarked-tower/premarked-tower.pdf) · [Repeated smoothing](repeated-smoothing/repeated-smoothing.pdf) · [Five-term construction](five-terms/five-terms.pdf) · [Lengths 5–16](periodic-lifts/periodic-lifts.pdf) · [Cubic BSG bound](cubic-bsg/cubic-bsg.pdf) · [Fourier coefficients](half-circle/half-circle.pdf) · [Compare the bounds](COMPARISON.md) · [Reproduce the checks](VERIFICATION.md)

Let $r_k(N)$ be the largest number of integers one can choose from $1,\dots,N$ without choosing a nonconstant arithmetic progression of length $k$. [Erdős problem 142](https://www.erdosproblems.com/142) asks for an asymptotic formula, first for three terms and then for every fixed length.

**The problem remains open.** This collection presents research preprints on the upper bound for three terms, constructions of large sets, and the structure of near-maximal examples. The papers are offered for review. Each proof comes with a statement of what has been checked.

## Main bounds

### Three terms

For every fixed $0<\epsilon<1/3.7351$ and all sufficiently large $N$, the upper-bound and lower-bound manuscripts give

$$
N\exp\left(-2.085826\sqrt{\log N}\right)
\le r_3(N)\le
N\exp\left(-c_\epsilon(\log N)^{1/3.7351-\epsilon}\right).
$$

The [multi-slot shuffling and coupled skipping paper](coupled-skipping/coupled-skipping.pdf) improves the upper-bound exponent past $1/4$ to every exponent strictly below $1/3.7351 \approx 0.2677304$, pairing an exact Gibbs posterior decomposition of multi-slot column shuffling with multi-cutoff coupled skipping over count-group interpolation; it also proves the exact $12/7$ physical list-price theorem at entropy coefficient $2$, and includes an [exact rational verifier](coupled-skipping/verify.py) and four [Lean 4 checks](coupled-skipping/lean/README.md). Its endpoint $1/3.7351$ remains open. The earlier [repeated smoothing paper](repeated-smoothing/repeated-smoothing.pdf) obtains every exponent below $1/4$ by repeated smoothing of a second-moment excess. The [linear-slope memory tower paper](slope-memory-tower/slope-memory-tower.pdf) improves the three-term lower bound to certified rate $\lambda = 580{,}518{,}525 / 10^9 = 0.580518525$ ($C_{4c} < 2.505331897$, $C_{\mathrm{nat}} < 2.085825624$), breaking below $2.505331900$ via linear-$x$ lower-floor memory slopes, exact $b(0)$-tightened parent bounds, a 31-tier dual-phase pre-marked ladder, and a unified cubic memory envelope, backed by a zero-float [exact rational verifier](slope-memory-tower/verify.py) and 26 [Lean 4 checks](slope-memory-tower/lean/README.md). The earlier [pre-marked sigma-asymmetric torus tower paper](premarked-tower/premarked-tower.pdf) establishes $\lambda = 0.580518489$ ($C_{4c} < 2.505332040$), and the [signed displacement paper](signed-tower/manuscript.md) establishes $\lambda = 0.580517$.

### Five terms

For $L=\log_2 N$ the [five-term paper](five-terms/five-terms.pdf) gives

$$
r_5(N)\gg N L^{-1/3}\,2^{-6(\log_2(3/2))^{1/3}L^{1/3}}.
$$

The coefficient of $L^{1/3}$ decreases from approximately **5.419597 to 5.017961** relative to [Alexander Stephen Donahue’s construction](https://github.com/0thernes/erdos-142-atlas/blob/58561c07aa30982ed1fe9545a3eb8e961358403e/lab/scale_stability/FiveTerms.tex). The idea is to give each prefix a weight equal to its distance to the nearest integer. The weight detects every failure of the doubled residues to form a real progression. The same lower bound applies to six terms by inclusion.

### Seven through thirty-two terms

The [higher-k lifts paper](higher-k-lifts/higher-k-lifts.pdf) combines matched-knot exact-affine linear tests ($\rho_1 = 6/7, 7/8, 8/9$), binary-tree decompositions at $U_{\max} = 1/2$ ($\rho_2 = 1/2$ for $k \ge 26$) and $Q_4 = \Phi_2 \Phi_3 \Delta^4$, exact Howell modular reductions over $\mathbb{Z}/16\mathbb{Z}$ and $\mathbb{Z}/27\mathbb{Z}$, and a mod-17 connected-component factorization to establish 20 new certified lower-bound records at $k = 12$ and $k = 14, \dots, 32$ (including all 16 Tier-5 lengths $k = 17, \dots, 32$), reaching **5.334066** at sixteen terms ($41.72\%$ below the [fixed reference table](COMPARISON.md) and $52.85\%$ below O'Bryant), **9.292149** at thirty-one terms, and **9.098392** at thirty-two terms ($54.51\%$ below O'Bryant), backed by a zero-float [exact verifier](higher-k-lifts/verify.py) and 24 zero-`Classical.choice` [Lean 4 checks](higher-k-lifts/lean/README.md). The earlier [periodic components paper](periodic-lifts/periodic-lifts.pdf) separates a periodic carry from an ordinary polynomial and combines the resulting digit constructions with sparse sets at the final degree, dropping the coefficient from 5.044652 to **3.287255** at eight terms and from 9.153163 to 5.796077 at sixteen relative to the [fixed reference table](COMPARISON.md). See the [exact checks](periodic-lifts/) for the finite computations behind that paper.

### Every fixed length

The [Rankin paper](rankin-constants/manuscript.md) gives a polylogarithmic bound in $k$ on the coefficients of the lower bounds with power $1/\lceil\log_2 k\rceil$. The large-$N$ limit is taken separately for each $k$.

### Additive structure

The [cubic Balog–Szemerédi–Gowers bound](cubic-bsg/cubic-bsg.pdf) finds a single subset of size at least $(1-\varepsilon)m/\sqrt K$ whose sum and difference sets each have size at most $O_\varepsilon(K^3)$ times the subset size, given energy at least $m^3/K$. It addresses the cubic case raised by [Reiher and Schoen](https://arxiv.org/pdf/2308.10245#page=2). For every fixed length $k$, a progression-free set $A$ of density $\alpha$ and size comparable to $r_k(N)$ therefore has normalized energy $E(A)/|A|^3\le\alpha^{1/3-o(1)}$ as $\alpha\to0$. The paper also treats every subset of $A$.

The [half-circle paper](half-circle/half-circle.pdf) bounds the number of normalized Fourier coefficients of modulus at least $2/\pi$ for these near-maximal sets. Writing $g=\log(1/\alpha)$, the bound is $O_{k,c}((1+g)^4/\log^2(2+g))$ when $|A|\ge c\,r_k(N)$. The [logarithmic mixing paper](logarithmic-mixing/manuscript.md) gives a polynomial of unspecified degree at every fixed positive threshold.

## Papers and supporting material

| Paper | Main contribution | Supporting files |
|---|---|---|
| [Multi-slot shuffling and coupled skipping](coupled-skipping/coupled-skipping.pdf) | Three-term upper bound for every exponent below $1/3.7351$ and exact $12/7$ physical list-price bound | [Source, exact verifier and four Lean files](coupled-skipping/) |
| [Linear-slope lower-floor memory towers](slope-memory-tower/slope-memory-tower.pdf) | Three-term lower bound at certified rate $\lambda = 0.580518525$ ($C_{4c} < 2.505331897$, $C_{\mathrm{nat}} < 2.085825624$) | [Source, exact verifier and two Lean files](slope-memory-tower/) |
| [Pre-marked sigma-asymmetric torus towers](premarked-tower/premarked-tower.pdf) | Earlier three-term lower bound at certified rate $\lambda = 0.580518489$ ($C_{4c} < 2.505332040$, $C_{\mathrm{nat}} < 2.085825742$) | [Source, exact verifier and two Lean files](premarked-tower/) |
| [Higher-k lifts via matched-knot tests, Howell reductions and mod-17 factorization](higher-k-lifts/higher-k-lifts.pdf) | 20 new certified lower-bound records at $k = 12$ and $k = 14\text{--}32$ ($C_{16} < 5.334066$, $C_{31} < 9.292149$, $C_{32} < 9.098392$) | [Source, zero-float verifier and Lean file](higher-k-lifts/) |
| [Repeated smoothing](repeated-smoothing/repeated-smoothing.pdf) | Three-term upper bound for every exponent below one quarter | [Source and four Lean files](repeated-smoothing/) |
| [A logarithmic saving](rank-saving/manuscript.md) | A separate sixth-root proof without the iterated logarithm | [Argument and earlier work](rank-saving/) |
| [Signed displacements](signed-tower/manuscript.md) | Three-term lower bound via a recursive torus construction | [Witness and exact verifier](signed-tower/) |
| [A two-thirds alphabet](five-terms/five-terms.pdf) | A weighted circle lemma and the five-term lower bound | [Source, Lean and finite tests](five-terms/) |
| [Periodic components](periodic-lifts/periodic-lifts.pdf) | Explicit lower-bound coefficients at lengths 5–16 and a general lifting criterion | [Source and four exact checks](periodic-lifts/) |
| [Constants in Rankin’s construction](rankin-constants/manuscript.md) | Dependence on progression length | [Reading guide](rankin-constants/) |
| [Fourier coefficients at the half-circle threshold](half-circle/half-circle.pdf) | Explicit fourth power with a logarithmic saving and restrictions on short signed relations | [Source and Lean tree estimate](half-circle/) |
| [Logarithmic Fourier mixing](logarithmic-mixing/manuscript.md) | Fourier moment estimates for near-extremal sets at every fixed length | [Scope](logarithmic-mixing/) |
| [A cubic bound in BSG](cubic-bsg/cubic-bsg.pdf) | Simultaneous sum and difference bounds and an energy estimate for all lengths | [Source and Lean entropy deductions](cubic-bsg/) |
| [Weighted rectangles](weighted-rectangles/manuscript.md) | Earlier estimates using weighted rectangles | [Six Lean deductions](weighted-rectangles/) |

## Reading and citing

[Comparison notes](COMPARISON.md) give a versioned benchmark, logarithm conversions and links to prior work. [Verification notes](VERIFICATION.md) separate the written proofs, formal deductions, finite tests and numerical certificates. None of the main asymptotic theorems has been fully formalized here. Dedicated standalone repositories contain identical copies of the [multi-slot shuffling and coupled skipping paper](https://github.com/ZachL111/coupled-skipping/tree/27340c7036088022dcb040d859e50594a6aa6116), the [linear-slope memory tower paper](https://github.com/ZachL111/slope-memory-tower/tree/15d167e0e3b0aa096db17cefa0140ac6e3bea91e), the [pre-marked sigma-asymmetric torus tower paper](https://github.com/ZachL111/premarked-tower/tree/7c91f433210d7180050ff82b6fa0324b1e65226a), the [higher-k lifts paper](https://github.com/ZachL111/higher-k-lifts/tree/34af0031f17c42945e39a3a80728c0950bd2d694) and the [repeated smoothing paper](https://github.com/ZachL111/repeated-smoothing/tree/29afc11f829779b9bca3a8c6802ca752a184997c) together with their checks.

For a particular result, please cite the individual manuscript, its author, and the Git commit identifying the version used. [CITATION.cff](CITATION.cff) identifies the collection.

## Authorship and review

Zachary J. Lewis is the human author. The author credits GPT-6.3 Astra (OpenAI), Claude Fable 5.2 (Anthropic), and Gemini 4 Neon (Google) as AI research assistants. The arguments have received model-assisted checks. Expert review remains open. The cited prior constructions and estimates belong to the authors identified in the individual manuscripts.
