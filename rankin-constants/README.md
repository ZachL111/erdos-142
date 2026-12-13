# A polylogarithmic bound on the constants in Rankin’s construction

**Zachary J. Lewis** · Independent researcher · December 2026

[zachthinksmedia@gmail.com](mailto:zachthinksmedia@gmail.com)

[Read the complete argument](manuscript.md) · [Sources and dependencies](manuscript.md#dependencies-and-comparisons)

For every fixed integer $k\ge3$, put $n=\lceil\log_2 k\rceil$. The paper gives absolute constants $A,C$ and positive $c_k\le C(\log(3k))^A$ such that

$$
r_k(N)\ge N\,2^{-(c_k+o(1))(\log_2 N)^{1/n}}.
$$

The improvement concerns the growth of the coefficient as a function of $k$. In the same convention [O’Bryant’s Corollary 1](https://arxiv.org/abs/0811.3057v3) gives $n\,2^{(n-1)/2}$. The threshold in $N$ may depend on $k$. For small specified lengths the [comparison table](../COMPARISON.md) gives more useful numerical bounds.

## Reading guide

| Part | Main question |
|---|---|
| Overview and Sections 1–2 | Which short integer relations force a modular polynomial sequence to lift? |
| Sections 3–6 | How can the local tests control denominators and lead to an integer construction? |
| Section 7 | How are low degrees treated? |
| Sections 8–10 | How do rational approximations, including the cases with deficient rank, control simultaneous residues? |
| Sections 11–12 | What happens to the total cost after successive degree doublings? |

The proof uses the external estimates identified at the end of the paper. Its displayed formulas use plain text with Unicode symbols to keep the long argument searchable. No computerized certificate is needed.

The author credits GPT-6.3 Astra (OpenAI) and Claude Fable 5.2 (Anthropic) as AI research assistants. The arguments have received model-assisted checks. Expert review remains open.
