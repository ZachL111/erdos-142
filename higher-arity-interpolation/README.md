# Higher-arity interpolation for three-term arithmetic progressions

**Zachary J. Lewis** · Independent researcher

[zachthinksmedia@gmail.com](mailto:zachthinksmedia@gmail.com) · December 2026

[Paper](higher-arity-interpolation.pdf) · [LaTeX source](main.tex) · [Exact verifier](verify.py) · [Lean checks](lean/README.md)

## Result

Let $r_3(N)$ be the largest size of a subset of the first $N$ positive integers
containing no nonconstant three-term arithmetic progression. Theorem 1.1
gives, for every fixed $0<\beta<1/3.73183$ and all sufficiently large $N$,

$$
r_3(N)\le N\exp\left(-c_\beta(\log N)^\beta\right)
$$

for some $c_\beta>0$. The endpoint and the asymptotic formula in Erdős
problem 142 remain open. The theorem concerns three terms only.

This paper builds on the public [replica-permutation paper at commit 29393e1f42d1](https://github.com/ZachL111/erdos-142/tree/29393e1f42d1cdb228e50ca50c3a28eb05492c03/replica-permutation).
It uses the analytic and contact results in Sections 2–5 of that paper and
the physical setup and lemmas in Section 6. The new interpolation and
the transfer to the integer bound are proved here.

| Argument | Physical threshold $A_0$ | Range of integer exponents |
|---|---:|---:|
| [Replica-permutation shuffling](../replica-permutation/) | 1.7338 | $\beta<1/3.7338$ |
| Higher-arity interpolation with $\lambda_2=0.9877$ | 1.73186 | $\beta<1/3.73186$ |
| Higher-arity interpolation with $\lambda_2=1.1792$ | 1.73183 | $\beta<1/3.73183$ |

## Proof guide

- **Section 2** states a sufficient list-price criterion for two sampling experiments with different cutoffs.
- **Section 3** interpolates a sum of low words between the one-word cubic estimate and a balanced sum of higher arity. The proof controls the extra axes and width, shuffles both signs, and extends the replica estimate to weights above one.
- **Section 4** transfers the new estimates to weighted moments and averages over experiments that share one initial sample space.
- **Section 5** proves the two parameter certificates. The high gain requires checking the value at zero and both sides of each cutoff. For the low gain, multiplying the surplus by the slot exponent gives exact quadratics along the possible minimizing edges. Both sets of parameters give a common margin of $10^{-5}$.
- **Section 6** checks the bounded and growing multiplicity cases and derives the integer theorem.

## Reproduction

From this directory, run the exact rational verifier with Python 3.9 or later.
It needs only the standard library. The verifier checks 13 edge quadratics
for the main parameters and 12 for the conservative parameters, the infinite
tails, both contact contradictions, nine named parameter rejections and a
quadratic with a negative interior minimum.

~~~
python3 -I -B verify.py
~~~

The [recorded output](verification.txt) ends in **PASS**. The independent
finite checks in Lean 4.33.1 require no Mathlib installation.

~~~
sh lean/check.sh
~~~

See the [scope and mapping](lean/README.md) and [recorded Lean output](lean/check-output.txt).
To rebuild the PDF, use pdfLaTeX with Latin Modern fonts.

~~~
pdflatex -no-shell-escape -halt-on-error main.tex
pdflatex -no-shell-escape -halt-on-error main.tex
~~~

The distributed PDF is named [higher-arity-interpolation.pdf](higher-arity-interpolation.pdf).
Build metadata may vary. File hashes are in [SHA256SUMS](SHA256SUMS).

## Status and disclosure

This is an unrefereed preprint without independent human peer review.
Lean checks selected algebraic deductions and rational inequalities.
The analytic arguments, the reduction to a finite certificate, and the
integer theorem rely on the written proofs.

Zachary J. Lewis is the sole human author. AI research assistance included
GPT-6.3 Astra and Codex (OpenAI), Gemini 4 Neon (Google), and Claude Fable 5.2
(Anthropic). Their contributions included the underlying method,
interpolation argument, numerical certificates, manuscript preparation and
model-assisted checks.
