# The question and the comparison with earlier bounds

## Which assertion is decided?

The [Erdős Problems entry](https://www.erdosproblems.com/773) asks for the maximum size of a Sidon subset of the first $N$ positive squares. One part asks whether the maximum has order $N^{1-o(1)}$ in the exponent. The [Formal Conjectures statement](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/773.lean#L35-L44) expresses this as an eventual lower bound for every fixed positive real loss. The formalization here contradicts that assertion at the single loss $10^{-120}$.

[Alon and Erdős (1985), pp. 201 and 203](https://www.tau.ac.il/~nogaa/PDFS/Publications2/An%20application%20of%20graph%20theory%20to%20additive%20number%20theory.pdf#page=3) discuss sums of distinct terms. The distinction matters. For instance, $1+49=25+25$ rules out a Sidon set under the convention in `Challenge.lean`. Requiring four distinct roots is stronger. The proof of `four_distinct_roots` covers the distinct-summand convention as well.

The additional question about arbitrary sets of $N$ roots asks whether the first $N$ positive roots minimize the largest Sidon subset of their squares. An upper bound for that particular choice of roots leaves the minimizing question open.

## Size of the saving

For the lower bound, [Bosio, Riblet and Tarr, Theorem 1.1](https://arxiv.org/pdf/2607.02728v2#page=2) recover $F(N)\gg N^{2/3}$ at $g=1$ and attribute that case to [Lefmann and Thiele](https://doi.org/10.1007/BF01299744). Their larger values of $g$ allow more representations per sum.

[Croot, Mao, Pohoata, Sheffer and Yip, Corollary 1.2](https://arxiv.org/pdf/2606.17487v2#page=3) give

$$
F(N)\le N\exp\left[-\left(\frac{\log 2}{2}-o(1)\right)
                      \frac{\log N}{\log\log N}\right].
$$

Write the right side as $N^{1-\eta(N)}$. Since $\eta(N)\to0$, eventually $\eta(N)\le 10^{-120}/2$. The ratio of the present upper bound to that right side is then at most $N^{-10^{-120}/2}$. This comparison is asymptotic. Neither the comparison nor the formalized proof supplies a practical threshold.

## The proof and its sources

The earlier project draft *Primitive rotations and a power bound for Sidon sets of squares* already proposed the exponent, the rotation scheme, an inverse strategy and a positive model. The [manuscript](Manuscript.md) explains the revised argument. Its Lean proof retains the earlier conditional reduction and discharges its three inputs. Among the steps are a nonnegative kernel estimate for varying Fourier grids, simultaneous lifting in the 2001-step argument, and a common finite law for comparing quadratic phases.

The pairing of directions was motivated by [Kravitz, Kuca and Leng, Lemma 6.1](https://arxiv.org/pdf/2407.08636v3#page=41). [Green and Tao](https://arxiv.org/abs/math/0503014) give background on inverse results for the third Gowers norm. In the present argument the rotation equations and the retained test function enter the recovery of one global quadratic wave. The prime input concerns the class $1\bmod 4$, as in [Kedlaya, Theorem 4.12](https://kskedlaya.org/ant/chap-primes-in-ap.html). The Lean proof uses a proved Mathlib result for the weighted prime sum.

## Limits of the search

The December 2026 review used indexed versions of the problem and discussion, the public Lean statement, and searches of the web and arXiv for Sidon subsets of the squares, exponent savings, rotations and formal solutions. The live problem page and forum could not be checked in full. Indexing delays, revisions and unpublished work limit the comparison. Novelty and priority remain undetermined.
