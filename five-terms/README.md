# A two-thirds alphabet for five-term progression-free sets

**Zachary J. Lewis** · Independent researcher · December 2026

[zachthinksmedia@gmail.com](mailto:zachthinksmedia@gmail.com)

[Paper](five-terms.pdf) · [LaTeX](main.tex) · [Lean](Circle.lean) · [Finite tests](finite.py)

For $L=\log_2 N$ the construction gives

$$
r_5(N)\gg N L^{-1/3}\,2^{-6(\log_2(3/2))^{1/3} L^{1/3}}.
$$

The binary coefficient is approximately **5.0179607405**. The same bound holds at every larger length by inclusion. The paper focuses on five and six terms.

## Idea

[Alexander Stephen Donahue](https://github.com/0thernes/erdos-142-atlas/blob/58561c07aa30982ed1fe9545a3eb8e961358403e/lab/scale_stability/FiveTerms.tex) used a sum of binary labels on prefixes and a digit alphabet of limiting density $3/5$. We use distance to the nearest integer as the weight, on a set of measure approaching $2/3$. A failed lift forces a positive and quantifiable contribution to the midpoint defect. These contributions cannot cancel. The example in Section 2 limits the test on arbitrary rectangular arrays. Compatible prefixes of a single integer have additional structure.

## Reproduction

Run the following from this directory. Two or three passes of pdfLaTeX resolve references. The output is `main.pdf`.

```sh
pdflatex -no-shell-escape -halt-on-error main.tex
pdflatex -no-shell-escape -halt-on-error main.tex
sh check.sh
python3 -B finite.py
```

The formal checks use Lean 4.33.1 with its standard library. The finite tests use Python 3.9 or newer. [Lean output](check-output.txt) and [finite output](finite-output.txt) are included.

## What Lean checks

All variables in [Circle.lean](Circle.lean) are integers. For rational inputs multiply the circle, gap, representatives, doubled residues, weights and step by a common denominator $Q$. Reverse the row if necessary. The intended applications have $Q>0$, $\eta>0$ and $0\le 2t\le Q$. A point has $-Q\le3x<Q$ and either $x\le-\eta$, $y=2x+Q$, $w=-x$ or $x\ge\eta$, $y=2x$, $w=x$. A step has difference $t$ or $t-Q$.

| Declaration | Inputs and conclusion |
|---|---|
| `shortStep` | Two points, a step and $3t\le Q$ force ordinary increment $t$. |
| `longStep` | Two points, a step, positive gap, $3t>Q$ and $2t\le Q$ force alternating signs with doubled increment $2t-Q$. |
| `midpoint` | Three points at an ordinary midpoint with a positive gap have nonnegative defect. If the endpoint signs differ, it is at least $2\eta$. |
| `circle` | Five points with the step and gap assumptions of the construction have nonnegative defect. Below $2\eta$ their doubled residues form a real progression. |
| `weightBin` | If the first and last sums are below $p+\eta$, the middle is at least $p$, and the defect of the other rows is nonnegative, the selected row has defect below $2\eta$. |

The two small sign lemmas `negLift` and `posLift` recover the corresponding residue from one point of known sign. The script inspects the five printed axiom reports. The finite program exhausts all admissible circle progressions for denominators 3 through 120, then tests all increasing progressions within the weight bins for three pairs of base and dimension. The proof of the general transfer, the quadratic avoidance argument and the asymptotic estimates are in the paper.

The author credits GPT-6.3 Astra (OpenAI) and Claude Fable 5.2 (Anthropic) as AI research assistants. The arguments have received model-assisted checks. Expert review remains open.
