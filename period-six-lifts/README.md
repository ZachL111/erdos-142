# A period-six exclusion for progression-free sets

Zachary J. Lewis, December 2026

[Paper](period-six-lifts.pdf) · [LaTeX](main.tex) · [Checks](verification.txt) · [Lean deductions](lean/PeriodSix.lean)

For every fixed length $k\ge 62$, Theorem 1 gives a lower bound for the largest progression-free subset of the first $N$ integers. The binary loss coefficient is below 14.371019593 at length 64 and below 29.598756257 at lengths 65 and 66. The power of the logarithm stays the same.

The new quadratic alphabet has measure $139/234$. On the exceptional period-six orbit, labels advance by a unit modulo three. The cuts on label 2 force two secant slopes with the same midpoint to have opposite signs. At length 68 the recurrence has enough samples to keep all periods through eight. The paper also uses a prime prefix to bound the number of independent values in the terminal polynomial.

The argument uses [periodic composition](../periodic-lifts/) and the [tier-six tree and higher-degree tests](../tier-six-lifts/). Section 5 fixes a reference family from [Donahue's five parameters](https://github.com/0thernes/erdos-142-battlespace-campaign-v67/blob/7a72d7859c03cd3903e19af727a130c497574a74/CampaignV67/RankinM14AndTier7M40.lean#L93-L110). The extension above length 128 is an extrapolation. No universal priority claim is made.

## Reproduction

Run from this directory with Python 3.10 or later, Lean 4.33.1 and pdfLaTeX.

```sh
shasum -a 256 -c SHA256SUMS
python3 -I -B verify.py
python3 -I -B verify.py --all
sh lean/check.sh
export SOURCE_DATE_EPOCH=1797984000 FORCE_SOURCE_DATE=1
for pass in 1 2 3; do pdflatex -halt-on-error -no-shell-escape main.tex || exit 1; done
```

The PDF build produces main.pdf. The [verifier](verify.py) checks 54 aligned words and six negative controls. It bounds logarithms by rational intervals and compares all 963 lengths from 62 to 1024 with the same reference rule. Divide the printed coefficient bounds by $10^9$. The second invocation prints all densities.

The [Lean output](lean/check-output.txt) covers the integer secant identity, alternating inequalities, congruence step, repeated label and width arithmetic. The proof of the full theorem, including the analytic transfer, is in the paper. OpenAI Codex assisted with derivation, separate proof checks, computations and writing. No independent human review is claimed.
