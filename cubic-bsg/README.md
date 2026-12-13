# A cubic bound in the Balog–Szemerédi–Gowers theorem

**Zachary J. Lewis** · Independent researcher · December 2026

[zachthinksmedia@gmail.com](mailto:zachthinksmedia@gmail.com)

[Read the paper](cubic-bsg.pdf) · [LaTeX source](main.tex) · [Lean supplement](Cubic.lean) · [Compiler output](check-output.txt)

## Result

Suppose $B$ is a nonempty set of $m$ elements of an abelian group, and at least $m^3/K$ ordered quadruples in $B$ solve $x+y=v+w$. For every $0<\varepsilon<1/2$ there is **one subset** $D\subseteq B$ with

$$
|D|\ge(1-\varepsilon)m/\sqrt K,\qquad
\max(|D+D|,|D-D|)\le e^4(8/\varepsilon)^9 K^3 |D|.
$$

[Reiher and Schoen, Theorem 1.2](https://arxiv.org/pdf/2308.10245#page=2) give a fourth power of $K$ for differences at this size. They obtain a cubic bound when large multiplicities carry sufficient energy and ask whether the same power holds in the other case. The new argument treats small multiplicities by spreading the sum or difference of two coupled elements. An intermediate element drawn with prescribed marginals allows three difference entropies to control either output. The [earlier rectangle argument](../weighted-rectangles/) gives weaker powers and separates the two subsets.

## Application to Erdős 142

Let $A\subseteq [N]$ have no nonconstant $k$-term progression and have size $M\ge c\,r_k(N)$ for fixed $c>0$ and $k\ge3$. Put $G=\log(N/M)$ and $a_k=1/\lceil\log_2 k\rceil$. Corollary 2 bounds the additive energy of **each** nonempty $B\subseteq A$ with $m=|B|$ by

$$
E(B)\le m^3\exp\left(-G/3+O_{k,c}\big((1+G+\log(M/m))^{a_k}\big)\right).
$$

The paper also allows each element of $A$ to lie in a bounded number of progressions, with the constant depending on that bound. The exponent $1/3$ here controls energy. The upper bound on $r_3(N)$ in [Repeated smoothing](../repeated-smoothing/) is unchanged.

## Verification

Run `sh check.sh` in this directory using Lean 4.33.1. There is no Mathlib dependency. To typeset the paper, run `pdflatex -no-shell-escape -halt-on-error main.tex` three times.

The file [Cubic.lean](Cubic.lean) represents observables by functions on a common sample space. The determination relation says that two points agreeing on the first observable agree on the second. The structure `Shannon` assumes monotonicity under determination, subadditivity and the inequality that bounds the entropy of a common output by mutual information. The values of the entropy function lie in a linearly ordered commutative ring. The observables used in the path argument take values in an arbitrary additive abelian group, expressed as a module over the integers.

| Lean declaration | Inputs and conclusion |
|---|---|
| `replaceVertex` | Conditional independence in entropy form and equal entropies of $(S,X)$ and $(S,Y)$ imply $H(S,X,V)\le H(S,Y,V)$. |
| `first` | The same independence identity and any variable $Z$ determined by $Y$ give the bound (10) for $X+Z$. |
| `secondSum` | The Shannon properties and the group laws give the sum estimate leading to (11), before substituting marginal entropies and $J$. |
| `secondDifference` | The corresponding difference estimate follows from the same assumptions. |
| `signedPath` | The previous results, conditional independence, equality of the two joint entropies, and the four marginal entropy equalities give the upper bound on both signed entropy increments used in (12). |
| `cubic` | Given the bounds on $\rho,L,L_S$, the two joint entropy estimates, the projection estimate, the averaged scaling inequality, the identity for $J$, the path bound and two cross-entropy bounds, the scalar conclusion is $g\le3u+9d+4$. |

The formal checks assume the stated entropy properties. The finite distributions, saturation argument, scaling lemma, large multiplicities, cross-entropy inputs and progression-free application are proved in the paper and remain outside the formalization. The theorem uses no numerical search.

The author credits GPT-6.3 Astra (OpenAI) and Claude Fable 5.2 (Anthropic) as AI research assistants. The arguments have received model-assisted checks. Expert review remains open.
