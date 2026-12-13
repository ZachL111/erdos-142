# Quantitative extraction from large additive energy

**Zachary J. Lewis** · Independent researcher · December 2026

[zachthinksmedia@gmail.com](mailto:zachthinksmedia@gmail.com)

[Read the proof](manuscript.md) · [Lean supplement](Rectangle.lean) · [Compiler output](check-output.txt)

The subsequent [cubic bound](../cubic-bsg/) improves both estimates and finds a single subset for sums and differences. This page retains the earlier method and checks.

Let $B$ be a nonempty finite subset of an abelian group of any torsion. Put $m=|B|$ and suppose that the number of solutions in $B$ to $x+y=z+w$ is at least $m^3/K$, with $K\ge1$.

* For every $0<\epsilon<1/2$ there is $D\subseteq B$ with $|D|\ge(1-\epsilon)m/\sqrt K$ and $|D-D|\ll_\epsilon K^{32/9}|D|$.
* A possibly different $D\subseteq B$ satisfies $|D|\gg mK^{-23/25}$ and $|D+D|\ll K^{88/25}|D|$.

The proof builds on [Reiher and Schoen](https://link.springer.com/article/10.1007/s00493-024-00092-5). The main new ingredient here is a weighted distribution on rectangles. It treats the smaller multiplicities without choosing one particular scale. These conclusions concern additive structure. A further argument is required to get an estimate for progression-free sets.

## Verification

Run `sh check.sh` from this directory. The only dependency is Lean 4.33.1. No Mathlib installation is required. Each statement in [Rectangle.lean](Rectangle.lean) gives its complete list of scalar hypotheses. The first four lemmas use an abstract linearly ordered commutative ring. The last two are polynomial identities over a commutative ring.

| Name | Role in the written proof |
|---|---|
| `edges` | Six assumed entropy inequalities imply the edge, joint and diagonal bounds of Section 4. |
| `difference` | The difference tests, expansion assumptions, rectangle estimate and definitions of $x,p$ imply $9G\le 32u+64E-8r-32e$. |
| `addition` | The corresponding sum test and definitions of $x,M,p$ imply $7G\le24u+8v+56E-9r-32e$. |
| `cutoffs` | In the last inequality with the two negative terms discarded, $25v\le2u$ implies $25G\le88u+200E$. |
| `middle` | Substituting $9t=2u$ into $9(4u-2t)$ gives $32u$. |
| `reflection` | Substituting $25t=2u$ into $50((u-2t)+(u-t))$ gives $88u$. |

The existence of the distributions, entropy inequalities, selection of subsets and interpretation of the parameters remain in the written proof.

The author credits GPT-6.3 Astra (OpenAI) and Claude Fable 5.2 (Anthropic) as AI research assistants. The arguments have received model-assisted checks. Expert review remains open.
