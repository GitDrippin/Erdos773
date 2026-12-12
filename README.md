# A fixed power saving for Sidon subsets of the squares

**Tyler Holland** · Lean 4 · [Erdős problem 773](https://www.erdosproblems.com/773)

The Lean proofs, manuscript and accompanying files are licensed under the [Apache License, Version 2.0](LICENSE) (`Apache-2.0`).

## Result

Let $F(N)$ be the maximum size of a Sidon subset of $\{1^2,2^2,\ldots,N^2\}$. A sum of two members determines its unordered pair of summands, with equal summands allowed. For all sufficiently large natural numbers $N$,

$$
F(N)<N^{1-10^{-120}}.
$$

Here $N$ counts positive roots. Both sides are compared in the reals. The fixed saving gives a negative answer to the almost-full growth question. The proof also finds a collision with four distinct roots, which covers the convention that only sums of unequal terms count.

Read the [independent statement](Challenge.lean), [proved interface](Solution.lean), [manuscript](Manuscript.md) or [verification guide](VERIFICATION.md).

## Exactly what is checked

The [Comparator configuration](comparator.json) names four declarations in `IndependentPowerAudit`. They have no hypotheses or parameters.

| Declaration | Mathematical content |
| --- | --- |
| `unconditional : Target` | The strict eventual bound on the maximum displayed above. |
| `explicit_bound : Explicit773` | A single threshold works for all $N$ at or above it and every eligible finite set of squares. |
| `no_almost_full : ¬ AlmostFull` | It is false that for each real $\epsilon>0$, eventually $F(N)\ge N^{1-\epsilon}$. Take $\epsilon=10^{-120}$. |
| `four_distinct_roots : RootClaim` | Eventually every $A\subseteq\{1,\ldots,N\}$ of size **at least** $N^{1-10^{-120}}$ contains pairwise distinct $x,y,u,v$ with $x^2+y^2=u^2+v^2$. |

The [original theorem and its two consequences](Unconditional773/Main.lean) are re-exported by `Solution`. The fourth theorem names the intermediate root result. The [base definitions](Erdos773/IndependentPowerAudit.lean) use the supremum of cardinalities over a finite filtered powerset. The empty set always qualifies, including when $N=0$. [Statement.lean](Unconditional773/Statement.lean) proves that the maximum is attained and that the bound on the maximum is equivalent to the quantified bound. [Checks.lean](Checks.lean) verifies an alternative formulation using sorted pairs and checks that $1+49=25+25$ breaks uniqueness.

## Relation to the question

The [public Lean conjecture](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/773.lean#L35-L44) uses exactly the positive roots $1$ through $N$. Its [Sidon predicate](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjecturesForMathlib/Combinatorics/Basic.lean#L57-L60) also allows equal summands, and its [maximum](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjecturesForMathlib/Combinatorics/Basic.lean#L184-L186) uses the same finite optimization. Here membership is written directly in a finset. The comparison with that external statement is by inspection. Its file and proof placeholder are absent from the import graph.

The distinction between a fixed exponent saving and a saving tending to zero matters in additive combinatorics. [Croot, Mao, Pohoata, Sheffer and Yip](https://arxiv.org/pdf/2606.17487v2#page=3) obtained the latter for this family. [Bosio, Riblet and Tarr](https://arxiv.org/pdf/2607.02728v2#page=2) recover the lower bound of order $N^{2/3}$ attributed to Lefmann and Thiele. The [literature comparison](Literature.md) explains the asymptotic improvement and the search limits. The optimal exponent, a usable threshold and the minimization question for arbitrary sets of roots remain outside this result. No claim of priority is made.

## Following the proof

The proof counts equal sums by multiplying a Gaussian integer by a primitive direction and by its conjugate. A first moment from a prime subfamily survives two approximations. The key inputs control correlation with a global quadratic wave and compare products of waves in one common positive model.

| Manuscript | Lean sources |
| --- | --- |
| Sections 1–3 and Q1, reduction and signed completion | [IndependentPowerAudit](Erdos773/IndependentPowerAudit.lean) |
| Q2–Q3, Fourier grids and the bounded cube | [Packet](Unconditional773/Packet.lean), [Cube](Unconditional773/Cube.lean) |
| Q4–Q8, simultaneous replacement, graphs, incidence and global recovery | [Signals](Unconditional773/Signals.lean), [Coupling](Unconditional773/Coupling.lean), [Graph](Unconditional773/Graph.lean), [Lattice](Unconditional773/Lattice.lean), [Recovery](Unconditional773/Recovery.lean), [Inverse](Unconditional773/Inverse.lean) |
| B, the common positive model | [Model](Unconditional773/Model.lean), [Angular](Unconditional773/Angular.lean), [ModelProof](Unconditional773/ModelProof.lean) |

The reduction `power_from_cube` takes three proofs. `Cube.cube_goal`, `Recovery.recovery_goal` and `model_verified` provide them. The only permitted axioms are `propext`, `Classical.choice` and `Quot.sound`. The four deliberate `sorry` declarations belong exclusively to the Challenge.

## Authorship and review

Tyler Holland supplied the research direction, prior work and proposed solution, chose the precise target and directed verification. An earlier AI-assisted project manuscript already stated the exponent and proposed the rotation argument. This repository contains the substantive proof, including that project's Lean reduction.

OpenAI Codex and AI agents developed the missing arguments, formalized the proof, ran checks, compared the literature and prepared the consolidated manuscript. Separate AI agents carried out internal formal and mathematical reviews. Codex also prepared this edition and its verification materials. The record does not attribute every earlier idea individually. No independent human peer review is claimed. [formalization.yaml](formalization.yaml) gives the source relationships, automation details and review status.
