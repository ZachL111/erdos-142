# Shorter lists in the three-term progression problem

**Zachary J. Lewis** · Independent researcher · December 2026

[Paper](shortened-transport.pdf) · [LaTeX](main.tex) · [Exact verifier](verify.py) · [Lean supplement](lean/README.md) · [Checksums](SHA256SUMS)

## The bound

Let $r_3(N)$ be the maximum size of a subset of the first $N$ positive
integers with no nonconstant three-term arithmetic progression.
Theorem 1.1 gives, for each fixed $0<\beta<500/1851$ and all
sufficiently large $N$,

$$
r_3(N)\le N\exp\big(-c_\beta(\log N)^\beta\big)
$$

with $c_\beta>0$. Equivalently in terms of the range of powers, for
every $0<\omega<1/4$ and every nonempty such set $E$,

$$
\log N\ll_\omega (3+\log(N/|E|))^{3.702+\omega}.
$$

The new threshold $500/1851=1/3.702$ exceeds the
[Conditional columns threshold](https://github.com/ZachL111/erdos-142/tree/dfe780e9115c8c30d08d3c1484c87de10329bd59/conditional-columns)
$10000/37109=1/3.7109$ by $44500/68688759$. This includes the old
endpoint itself. The new endpoint, an effective crossover and the
asymptotic equivalent in [Erdős problem 142](https://www.erdosproblems.com/142)
remain open.

## Proof guide

The lists in the title consist of frequencies. If their cardinalities
are $L^{B_i}$, the quantity at issue is
$P(u)=\sum_i(B_i-u)_+$. Sections 2 to 6 build a cover with a small
value of $P(v)$. Sections 7 to 18 give a lower bound for $P(t)$ on
the same lists. The two thresholds differ.

* [Section 2](cells.tex) chooses a single sum length for every
  probability law on the selected alphabet. If the entropy scale
  is $L^{\nu+o(1)}\log L$, the length is $L^{1-\nu+o(1)}$.
  [Section 3](contact.tex) then fixes one law and the observations
  used in the [witness construction](masks.tex) and [counts](counts.tex).
* [Proposition 6.1](names.tex) prices the lists at $v=1-\nu$.
  The proof distinguishes bounded and growing ratios of the entropy
  scale to $\log L$.
* [Section 7](return.tex) controls returns to translated boxes,
  including alphabets from which many repeated letters can be drawn.
  [Proposition 8.1](packing.tex) gives the lower bound at $t$.
  For $0\le\nu\le0.004$ take $t=1.00001$. For
  $0.004<\nu\le0.1495$ take $t=0.9965$. In both cases $v<t$.
  The proof absorbs the lists of size at most $L^t$ before applying
  the cubic estimate. This is what allows the comparison in equation (2).
* Sections 9 to 17 use one [classification](panels.tex) for the
  different sample lengths. They combine two [tail estimates](tails.tex)
  with [insertion](insertion.tex), [vector moments](vector.tex) and
  a [column test](columns.tex). The [projection argument](projection.tex)
  discusses the real interpolation order also used independently by
  [Donahue](https://github.com/0thernes/erdos-142-atlas/tree/d650fc03fd1826d69f68dd76736cfc3a1ebcbda3/lab/five_fronts/matching).
* [Section 18](assembly.tex) gives the weighting, reduces the
  unbounded domain to a finite test and returns to the integer
  interval. [References](references.tex) link to specific revisions
  of the earlier work.

## Reproduce the checks

Run the following in this directory with Python 3.10 or later
and Lean 4.33.1. The scripts require only the Python standard
library and Lean's bundled libraries.

~~~sh
python3 -I -B verify.py
sh lean/check.sh
~~~

The [first table](weights-small.tsv) and [second table](weights-large.tsv)
contain exact decimal inputs. The verifier normalizes the weights,
checks all parameter conditions used in the finite tests, checks the
two unbounded directions and evaluates all cuts. The minimum excesses
are rounded down here.

| Range of $\nu$ | Cuts | $B$ values per cut | Minimizing $(s,B,d)$ | Excess |
|---|---:|---:|---|---:|
| $[0,0.004]$ | 31 | 7 | $(0.65,B_P,4.284)$ | 0.00054938 |
| $(0.004,0.1495]$ | 30 | 5 | $(0.51,P_*,0)$ | 0.00166692 |

The [recorded run](verification.txt) includes the exact minimizers,
nine negative controls and byte comparisons against the four
generated Lean files. The [Lean output](lean/check-output.txt)
lists the axioms for each theorem. These checks cover finite
calculations and selected algebra. The Fourier, entropy and
probability estimates, the reduction to the tests and the deduction
of the interval theorem depend on the written proofs.

To rebuild the paper, keep all the TeX sources together. The
distributed PDF uses pdfTeX 1.40.29 from TeX Live 2026.

~~~sh
export SOURCE_DATE_EPOCH=1798070400 FORCE_SOURCE_DATE=1
for pass in 1 2 3
do
  pdflatex -no-shell-escape -halt-on-error -interaction=nonstopmode \
    -file-line-error -jobname=shortened-transport main.tex || exit 1
done
~~~

## Authorship and review

Zachary J. Lewis is the sole human author. Codex (OpenAI) assisted
with the arguments, writing, computations and checks. A separate
model-assisted review examined the analytic argument and reconstructed
the numerical comparison. The manuscript credits earlier contributions
to the series. This preprint has had no independent human peer review.
