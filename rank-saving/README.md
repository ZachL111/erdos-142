# A logarithmic saving in the rank cost of Roth's theorem

[Read the proof](manuscript.md) · [Comparison](../COMPARISON.md) · [Research collection](../README.md)

The note gives the sixth-root upper bound with no iterated logarithm in the exponent. The main argument is in Sections A6 and A7. Given an initial density $\alpha$ and $\ell=3+\log(2/\alpha)$, the proof tracks the Fourier mass carried by the frequencies of the almost-periods.

* Below the threshold $\ell$, a spectrum of one of the two sifted sets suffices. The rank increases by at most $O(\ell^3)$.
* At or above the threshold, the rank cost can be $O(\ell^4)$, but the density increases by at least a factor $\ell/2$. This can happen only $O(\ell/\log\ell)$ times.

The final rank is $O(\ell^5/\log\ell)$. Multiplying by the logarithmic radius cost $O(\ell\log\ell)$ gives $O(\ell^6)$.

This proof is useful for seeing where the logarithm is saved. The [stronger paper](../repeated-smoothing/repeated-smoothing.pdf) uses another argument. The separate note records related prior public work by B. C. Kiral and its withdrawal. It has received a model-assisted adversarial check. Its reasoning is given in full in the text.
