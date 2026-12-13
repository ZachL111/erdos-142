# Signed displacements in a torus construction for three-term progression-free sets

**Zachary J. Lewis**<br>
Independent researcher

[Read the manuscript](manuscript.md)

For all sufficiently large $N$, the construction gives

$$
       r_3(N)\ge N\exp\left(-2.085831\sqrt{\log N}\right)
$$

with natural logarithms. The proof uses a signed displacement in a recursive torus construction and an exact rational certificate for a volume rate of $0.580517$. The asymptotic formula in [Erdős problem 142](https://www.erdosproblems.com/142) remains open.

## Reproduce the calculation

Download the files in this directory together. From that directory, run

~~~sh
python3 -B verify.py
~~~

The program requires Python 3.9 or later and uses only the standard library. A successful run finishes with **PASS**. The two rows in [witness.txt](witness.txt) are the full input. No numerical optimization or network access is needed.

| File | Purpose |
|---|---|
| [manuscript.md](manuscript.md) | Complete argument, prior constructions and scope of the theorem |
| [witness.txt](witness.txt) | Integer values of the two interpolants on a uniform grid |
| [verify.py](verify.py) | Exact checks of the finite certificate and constants |
| [verification.txt](verification.txt) | Expected output |

The computer checks the inequalities at the test points. The manuscript proves the interpolation bound between them, the geometric argument and the transfer to integer sets.

GPT-6.3 Astra (OpenAI) and Claude Fable 5.2 (Anthropic) served as AI research assistants.
