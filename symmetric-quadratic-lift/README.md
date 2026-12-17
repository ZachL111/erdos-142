# A symmetric quadratic lift for eight-term progression-free sets

**Zachary J. Lewis** · Independent researcher · December 2026

[zachthinksmedia@gmail.com](mailto:zachthinksmedia@gmail.com)

[Paper](symmetric-quadratic-lift.pdf) · [LaTeX](main.tex) · [Exact verifier](verify.py) · [Recorded output](verification.txt) · [Lean checks](lean/README.md)

## Result

For $r_8(N)$, the largest size of an eight-term progression-free subset of $\{1,\ldots,N\}$, Theorem 1 gives

$$
r_8(N)\ge N\,2^{-(C+o(1))(\log_2 N)^{1/3}},\qquad
C=3\left(2\log_2(4/3)\log_2(1/\rho)\right)^{1/3}.
$$

The quadratic step has effective density per digit

$$
\rho=\frac13(1+10^{-93})^{1/B},\qquad B=100000000040000000004.
$$

This crosses the previous threshold $1/3$. The coefficient improvement relative to the eight-term row of [Periodic components](../periodic-lifts/) is strictly between $9.9739607663\cdot10^{-114}$ and $9.9739607664\cdot10^{-114}$. The two coefficients agree at customary display precision. The proof gives an asymptotic improvement with a very large fixed block dimension and no useful finite crossover estimate. [Erdős problem 142](https://www.erdosproblems.com/142) remains open.

The earlier coefficient is $3(2\log_2(4/3)\log_2 3)^{1/3}$. Alexander Stephen Donahue's [Tier-3 verification at revision 0df0e4f](https://github.com/0thernes/erdos-142-tier3-periodic-lifts-lean4/tree/0df0e4f278de3614185206f65cee0f65e7b2d514) checks finite ingredients and numerical comparisons for that bound. The present proof retains its linear density and terminal exponent.

## Reading the paper

1. Section 2 assigns displacements to auxiliary intervals using functions on cell labels. An elementary probability estimate gives the requisite finite families of functions.
2. Section 3 rules out a prescribed eight-position displacement, turns cell coincidences into exact equalities and classifies the resulting reflection symmetries.
3. Section 4 tests the period-three profiles using three further coordinates. Strictly interior arcs are important in this step.
4. Sections 5 and 6 use the reflection symmetries to control two weighted sums. A positive lower bound detects the remaining period-three profiles.
5. Sections 7 and 8 apply the binning and digit arguments, then compare the coefficients with rational enclosures.

## Reproduction

Run these commands in the paper directory with Python 3.9 or later and [Lean 4.33.1](lean/lean-toolchain). Both checks use only their respective standard installations.

~~~sh
python3 -I -B verify.py
sh lean/check.sh
~~~

The Python verifier works on the eight positions of a possible progression. It checks the displacement and slope tests, all equality lines and their intersections, the marker profiles, the radial integrals and the numerical margins. It includes controls with zero displacement and with both endpoints of the full-width marker intervals allowed. It certifies the change in the coefficient by enclosing the old and new values in adjacent units of $10^{-140}$. The existence proof for the functions on cell labels does not require enumerating the block.

The [Lean source](lean/SymmetricQuadraticLift.lean) checks 12 selected declarations, including a second way to verify the radial interval exclusions by signed divided differences. See [verification details](lean/README.md) for coverage and limitations. The analytic arguments and the progression-free set construction remain paper proofs.

To rebuild the PDF, run the following command twice with pdfLaTeX.

~~~sh
pdflatex -halt-on-error -no-shell-escape -jobname=symmetric-quadratic-lift main.tex
~~~

The [manifest](SHA256SUMS) lists the release files. OpenAI Codex assisted with the mathematical construction, exposition and verification. This research preprint is offered for expert review.
