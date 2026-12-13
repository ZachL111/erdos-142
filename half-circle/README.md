# Fourier coefficients at the half-circle threshold for large progression-free sets

**Zachary J. Lewis** · Independent researcher · December 2026

[zachthinksmedia@gmail.com](mailto:zachthinksmedia@gmail.com)

[Read the paper](half-circle.pdf) · [LaTeX source](main.tex) · [Proof supplement](Cuts.lean) · [Lean output](check-output.txt)

For fixed $k\ge 3$, suppose $A\subseteq[N]$ has no nonconstant $k$-term arithmetic progression and $|A|\ge c\, r_k(N)$ with fixed $c>0$. Let $g=\log(N/|A|)$ and let $P$ be a prime between $4N$ and $8N$. Theorem 1 bounds the number of residues $\gamma$ satisfying

$$
\left|\frac1{|A|}\sum_{x\in A}\exp(2\pi i\gamma x/P)\right|\ge \frac2\pi
$$

by $O_{k,c}((1+g)^4/\log^2(2+g))$. The result also allows a bounded number of progressions through each point and a small loss in the average Fourier modulus.

The [earlier mixing estimate](../logarithmic-mixing/manuscript.md) gives a polynomial bound of unspecified degree at each fixed positive threshold. This paper gives an explicit fourth power and logarithmic saving at the first Fourier coefficient of a uniform semicircle. Theorem 2 also extracts a large family with no short signed relation under a hereditary sumset condition. Neither result determines the asymptotic size of $r_k(N)$.

## Verification

Run `sh check.sh` here with Lean 4.33.1. No Mathlib checkout is needed. To rebuild the PDF, run `pdflatex -no-shell-escape -halt-on-error main.tex` three times.

The formal supplement proves the binary tree estimate in Lemma 3. For an arbitrary state space, each node has two transitions. The acceptance test is applied to the final state. The forced-choice test is applied before the next transition. Its hypothesis is that whenever the test holds, at most one of the two next states has any accepted completion at the remaining depth.

- `Cuts.emptyMass` shows that a subtree with no accepted completion has weighted count zero.
- `Cuts.binaryBound` bounds the sum of $2^H$ over all accepted strings of length $n$ by $2^n$, where $H$ counts the forced choices on that string.

The Fourier estimates, construction of the translations, proof of the forced-choice hypothesis, probability estimates and the rest of the argument remain in the written proof.

The author credits GPT-6.3 Astra (OpenAI) and Claude Fable 5.2 (Anthropic) as AI research assistants. The arguments have received model-assisted checks. Expert review remains open.
