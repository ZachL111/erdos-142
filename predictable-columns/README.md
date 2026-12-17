# Predictable columns and three-term progressions

**Zachary J. Lewis** · Independent researcher · December 2026

[zachthinksmedia@gmail.com](mailto:zachthinksmedia@gmail.com)

[Paper](predictable-columns.pdf) · [LaTeX](main.tex) · [Exact checks](verify.py) · [Lean supplement](lean/README.md)

## Result

Let $r_3(N)$ be the largest size of a subset of the first $N$ positive
integers containing no nonconstant three-term arithmetic progression.
Theorem 1.1 proves that for each fixed $0<\beta<20000/74257=1/3.71285$,

$$
r_3(N)\le N\exp\left(-c_\beta(\log N)^\beta\right)
$$

for all sufficiently large $N$, where $c_\beta>0$. For a nonempty
progression-free set $E$, put $L=3+\log(N/|E|)$. The underlying estimate
is $\log N\ll_\omega L^{3.71285+\omega}$ for every fixed $0<\omega<1/4$.

The new result includes the previous threshold $625/2321$ itself.
The endpoint $20000/74257$, the exponents $1/3$ and $1/2$, and the
asymptotic equivalent in [Erdős problem 142](https://www.erdosproblems.com/142)
remain open.

| Paper in this collection | Range of fixed exponents |
|---|---:|
| [Replica-permutation shuffling](../replica-permutation/) | $\beta<1/3.7338$ |
| [Higher-arity interpolation](../higher-arity-interpolation/) | $\beta<1/3.73183$ |
| [Multiscale restriction](../multiscale-restriction/) | $\beta<1/3.7227$ |
| [Histogram entropy](../histogram-pricing/) | $\beta<7/26$ |
| [Double compression](../double-compression/) | $\beta<1/3.7138$ |
| [Conditional splitting](../conditional-splitting/) | $\beta<1/3.7136$ |
| Predictable columns | $\beta<1/3.71285$ |

## Proof

Lemma 3.1 controls the number of sampled symbols that fall in a
prescribed set for every possible prefix of a word. Lemma 3.2
uses this to bound the sizes of columns whenever the next symbol
has conditional probability at least $L^2$ times the reciprocal
nominal alphabet size.

Proposition 4.1 uses the sampled column bound before applying
a projection, and the original column bound in two Gram matrices.
Each of the three terms in the decomposition then gains from the
same predictable positions. Section 5 combines this argument
with the insertion and skipping estimate in the multiscale paper.
Section 6 gives the deduction for the interval.

## Verification

Run these commands from this directory with Python 3.9 or later
and the [pinned Lean toolchain](lean/lean-toolchain).

~~~
python3 -I -B verify.py
sh lean/check.sh
shasum -a 256 -c SHA256SUMS
~~~

Compare with [verification.txt](verification.txt) and
[lean/check-output.txt](lean/check-output.txt). The Python program
uses only the standard library. It checks the column exponents,
exact rational parameters, scalar inequalities via vertices and slopes,
three negative controls and the interval parameters. The Lean files
verify 14 selected finite deductions. The analytic estimates, asymptotic
arguments and full progression theorem rely on the written proofs.
The preprint is AI-assisted and has not undergone independent human
peer review.

Build the PDF by running this command three times.

~~~
pdflatex -no-shell-escape -halt-on-error -interaction=nonstopmode -jobname=predictable-columns main.tex
~~~

PDF timestamps and document identifiers may differ across builds.
