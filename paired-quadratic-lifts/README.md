# Paired quadratic lifts for progression-free sets

**Zachary J. Lewis** · Independent researcher · December 2026

[zachthinksmedia@gmail.com](mailto:zachthinksmedia@gmail.com)

[Paper](paired-quadratic-lifts.pdf) · [LaTeX](main.tex) · [Exact verifier](verify.py) · [Recorded output](verification.txt) · [Lean checks](lean/README.md)

## Result

Write $r_k(N)$ for the largest cardinality of a subset of $\{1,\ldots,N\}$ with no nonconstant arithmetic progression of length $k$. With $L=\log_2 N$, Theorem 1 gives

$$
r_k(N)\ \ge\ N\,2^{-C_k L^{1/3}-O(\log L)},\qquad
C_k=3\left(2\gamma_k\log_2(1/\rho_{1,k})\log_2(1/A_k)\right)^{1/3}.
$$

Each pair of quadratic digits uses a region of area $A_k$, giving effective density $\sqrt{A_k}$ per digit. The bounds for six terms follow from the five-term construction by inclusion.

| Length | Linear density | Quadratic pair area | Terminal exponent | Previous coefficient | New coefficient |
|---|---|---|---|---|---|
| 5 and 6 | $2/3$ | $1955/31104$ | $1$ | $>5.017960740517$ | $<5.014554416209$ |
| 7 | $3/4$ | $11/168$ | $2/3$ | $>3.888986097094$ | $<3.887768454798$ |

These comparisons use the exact prior quadratic densities $1/4$ and $23/90$ from [Five terms](../five-terms/) and [Periodic components](../periodic-lifts/). Alexander Stephen Donahue's [Tier-3 verification at revision 0df0e4f](https://github.com/0thernes/erdos-142-tier3-periodic-lifts-lean4/tree/0df0e4f278de3614185206f65cee0f65e7b2d514) certifies finite ingredients and numerical comparisons for those earlier bounds. The new paired sets improve the leading coefficients. The power $1/3$ is unchanged. [Erdős problem 142](https://www.erdosproblems.com/142) remains open.

## The argument

The first coordinate of a pair lies in $[0,1/3)$. Its position determines the interval or pair of arcs allowed in the second coordinate. Proposition 2 proves that any allowed circle quadratic in the first coordinate has alternating third differences whose initial value is either zero or negative. A column sum removes the negative possibility in every pair. A sum of squares then confines each first coordinate to a single strip. Lemmas 3 and 4 lift both coordinates with the same multiplier and count the resulting integer words.

## Reproduction

Run these commands in this directory with Python 3.9 or later and [Lean 4.33.1](lean/lean-toolchain). Both checks use only their respective standard installations.

~~~sh
python3 -I -B verify.py
sh lean/check.sh
~~~

The Python verifier checks the exact areas, all 102 pairs and 85 triples in the five-term test, the seven-term scalar bounds and strict rational enclosures of all four coefficients. It separately tests every rectangle sequence by signed divided differences, pruning impossible prefixes. The default run includes seven altered inputs and two relaxed examples. The tables are embedded in the script.

The [Lean file](lean/PairedQuadraticLifts.lean) checks 15 declarations, including integer congruence arguments, both area comparisons, the five-term strip enumeration and rational arithmetic for the logarithm estimates. The paper gives the continuum proofs, digit transfer, analytic logarithm bounds and references for the inherited inputs. See [Lean verification details](lean/README.md) for exact scope.

To rebuild the paper with pdfLaTeX, run the following command twice.

~~~sh
pdflatex -halt-on-error -no-shell-escape -jobname=paired-quadratic-lifts main.tex
~~~

The [manifest](SHA256SUMS) lists the release files. OpenAI Codex assisted with the mathematical construction, exposition and verification. This research preprint is offered for expert review.
