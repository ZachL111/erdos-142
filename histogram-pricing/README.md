# Histogram entropy and three-term arithmetic progressions

**Zachary J. Lewis** · Independent researcher · December 2026

[zachthinksmedia@gmail.com](mailto:zachthinksmedia@gmail.com)

[Paper](histogram-pricing.pdf) · [LaTeX](main.tex) · [Exact checks](verify.py) · [Lean supplement](lean/README.md)

## Integer upper bound

For every fixed $0<\beta<7/26$ and all sufficiently large $N$,
Theorem 1.1 gives

$$
r_3(N)\le N\exp\left(-c_\beta(\log N)^\beta\right)
$$

for some $c_\beta>0$. Equivalently, for every fixed $\epsilon>0$ and
every nonempty set $E$ in the first $N$ integers containing no
nonconstant three-term arithmetic progression,

$$
\log N \ll_\epsilon (3+\log(N/|E|))^{26/7+\epsilon}.
$$

The endpoint $7/26$ remains open. The result concerns the upper bound
for three terms. It leaves the ratio asymptotic in
[Erdős problem 142](https://www.erdosproblems.com/142) open.

| Argument | Range of fixed exponents |
|---|---:|
| [Replica-permutation shuffling](../replica-permutation/) | $\beta<1/3.7338$ |
| [Higher-arity interpolation](../higher-arity-interpolation/) | $\beta<1/3.73183$ |
| [Multiscale restriction](../multiscale-restriction/) | $\beta<1/3.7227$ |
| Histogram pricing | $\beta<7/26$ |

## Entropy of a histogram

Take $s$ independent random sets with the same distribution, each of size
at most $K$. Their histogram counts how often each vertex occurs.
Partition each set into parts by a common deterministic rule.
Write $\rho_B$ for the probability of seeing a particular part $B$.
Theorem 1.2 bounds the minimum of

$$
\sum_B \rho_B\left(1+\log\frac{1}{s\rho_B}\right)
$$

by the histogram entropy per set plus $O(K\log D)$, with $D$ as defined
in the theorem. If each vertex has probability at most $1/s$, the
reverse bound holds with additive error $K$. Both sides use the original
number of samples, even when the vertex events overlap.

- Section 2 converts a randomized partition to a deterministic rule using a finite coding argument.
- Sections 3–4 add Poisson noise to the counts and split the slots of a row into two halves recursively. A local optimization chooses which parts to merge. Recording the number of creations of each part in reverse order controls the cost of passing from one half to the next.
- Section 5 applies the theorem to rare tests and transfers the entropy estimate to every required collection of names and block length.
- Section 6 uses the general growing-list theorem and the physical estimate from [the replica-permutation paper](https://github.com/ZachL111/erdos-142/tree/29393e1f42d1cdb228e50ca50c3a28eb05492c03/replica-permutation), Theorems 5.16 and 6.2, with the list threshold equal to one in the growing case. The preceding multiscale paper is included for comparison.

## Reproduction and scope

Run the following from this directory with Python 3.9 or later and
Lean 4.33.1. Both checks use their standard libraries.

~~~
python3 -I -B verify.py
sh lean/check.sh
~~~

The [exact output](verification.txt) covers the rational margins,
ten finite laws for the one-slot optimization, 124 expansions of
the noise-averaged likelihood, 1,024 count reconstructions and nine
negative controls. The finite laws are generated inside the script.
The [Lean scope](lean/README.md) and [output](lean/check-output.txt)
describe the 21 deductions checked in Lean. The entropy estimates,
the recursive construction and the integer upper bound rely on written
proofs. The preprint has no independent human peer review.

To rebuild the paper with Latin Modern fonts installed, use

~~~
pdflatex -no-shell-escape -halt-on-error main.tex
pdflatex -no-shell-escape -halt-on-error main.tex
pdflatex -no-shell-escape -halt-on-error main.tex
~~~

The distributed PDF is named [histogram-pricing.pdf](histogram-pricing.pdf).
Metadata can vary between builds. See [SHA256SUMS](SHA256SUMS)
for the distributed file hashes.

## Authorship and assistance

Zachary J. Lewis is the sole human author. AI research assistance
included GPT-6.3 Astra and Codex (OpenAI), Gemini 4 Neon (Google)
and Claude Fable 5.2 (Anthropic). Contributions across this work
and its predecessors included the underlying method, the entropy
argument, manuscript preparation, verification code and separate
model-assisted proof checks.
