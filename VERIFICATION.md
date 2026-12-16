# Verification guide

[Research collection](README.md) · [Comparison](COMPARISON.md) · [SHA-256 manifest](SHA256SUMS)

## Reproduce the checks

Run these commands from the repository root with Python 3.9 or later and Lean 4.33.1. No external Python packages or Mathlib checkout are needed. The Lean scripts can use `LEAN=/path/to/lean` or the toolchain file in their directory.

```sh
python3 -B coupled-skipping/verify.py
python3 -B signed-tower/verify.py
python3 -B five-terms/finite.py
python3 -B periodic-lifts/affine.py
python3 -B periodic-lifts/quadratic.py
python3 -B periodic-lifts/quartic.py
python3 -B periodic-lifts/verify.py
python3 -B coefficients.py
sh coupled-skipping/lean/check.sh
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
| [Multi-slot shuffling and coupled skipping](coupled-skipping/) | The [exact rational verifier](coupled-skipping/verification.txt) certifies all finite rational margins for $A_0=1.7351$, $A_0=1.7352$, and $12/7$ with zero float tolerances. The four [Lean files](coupled-skipping/lean/README.md) check Gibbs-shuffle elimination, coupled-skipping rearrangement and monotonicity, three-way blend identities, and abstract plus exact-integer contact assembly. [Lean output](coupled-skipping/lean/check-output.txt) | Analytic estimates, Bohr hosts, entropy transport, contact extraction, count-group interpolation, probabilistic skipping, interval transfer |
| [Repeated smoothing](repeated-smoothing/lean/README.md) | The four files check selection, budget inequalities, moment choice and abstract iteration under stated hypotheses. [Output](repeated-smoothing/lean/check-output.txt) | Analytic estimates, Bohr sets, repeated smoothing, production of the iteration hypotheses, interval transfer |
| [A logarithmic saving](rank-saving/) | Model-assisted mathematical review of the separate sixth-root argument | All analytic and counting steps, including the energy split in Section A6 |
| [Signed displacements](signed-tower/) | The exact rational verifier checks 64,007 evaluations and the final logarithm estimate. [Output](signed-tower/verification.txt) | Geometry, control between the test points, induction on depth and transfer |
| [Two-thirds alphabet](five-terms/) | [Lean](five-terms/check-output.txt) checks the local rational inequality after clearing denominators and the single-row bin estimate. [Finite tests](five-terms/finite-output.txt) check all relevant rows through modulus 120 and three digit examples. | General counting and lifting, quadratic avoidance and asymptotic optimization |
| [Periodic components](periodic-lifts/) | Four exact programs check affine regions, quadratic masks, quartic labels and the exceptional partition at length fifteen. | General decomposition, passage to the digit map, graph construction, asymptotic optimization |
| [Fourier coefficients at the half-circle threshold](half-circle/) | [Lean](half-circle/check-output.txt) bounds the weighted count of accepted binary strings, assuming at most one viable branch at each forced choice. | Sumset and Fourier estimates, torus translations, verification of the forced choices, probabilities and moment bounds |
| [Cubic BSG](cubic-bsg/) | [Lean](cubic-bsg/check-output.txt) verifies the signed entropy comparisons from the stated Shannon properties, conditional independence and marginal equalities, and the scalar deduction of the cubic bound. | Entropy properties, the coupling and scaling arguments, large multiplicities, cross-entropy estimates and the application to progressions |
| [Weighted rectangles](weighted-rectangles/) | [Lean](weighted-rectangles/check-output.txt) checks six algebraic implications or identities over an abstract ring. | Combinatorial, entropy and probabilistic arguments providing the hypotheses |
| [Rankin constants](rankin-constants/) and [Fourier mixing](logarithmic-mixing/) | Model-assisted mathematical review of the arguments | The written proofs and their stated external inputs |
| [Comparison](coefficients.txt) | The decimal calculation reproduces the table from the listed densities. | Validity, range and interpretation of each bound |

The formal files print axiom reports for selected declarations. The reports contain only standard Lean foundational axioms. The checks neither replace expert review nor formalize the main asymptotic bounds in full.

## Rebuild the PDFs

Run the following in each of [coupled-skipping](coupled-skipping/), [repeated-smoothing](repeated-smoothing/), [five-terms](five-terms/), [periodic-lifts](periodic-lifts/), [cubic-bsg](cubic-bsg/) and [half-circle](half-circle/) with pdfLaTeX (or Tectonic for `coupled-skipping`) and Latin Modern fonts.

```sh
pdflatex -no-shell-escape -halt-on-error main.tex
pdflatex -no-shell-escape -halt-on-error main.tex
pdflatex -no-shell-escape -halt-on-error main.tex
```

The result is `main.pdf`. The bibliography is embedded in each source. The distributed PDFs have names matching their directories.
