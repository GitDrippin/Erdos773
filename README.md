# A fixed power saving for Sidon subsets of the squares

**An AI-assisted research project addressing [Erdős Problem #773](https://www.erdosproblems.com/773).**

**The question:** Can we select a very large subset of the first $N$ positive squares without ever getting the same sum from two different unordered pairs? In particular, can the size of such a subset grow like $N$ raised to an exponent approaching 1?

**The result:** This project presents a Lean-formalized negative answer to the almost-full growth question studied by Alon and Erdős in 1985. The bound has a fixed positive saving in the exponent, ruling out growth of the form $N^{1-o(1)}$. The separate minimization question in Problem #773 remains open in this work.

**Verification status:** The recorded local Lean 4, Comparator, con-ron and NanoDa checks passed. All four compared Solution theorems have no unresolved proof placeholders and use only the three standard Lean axioms: `propext`, `Classical.choice` and `Quot.sound`. Official registry verification and independent human peer review have not yet been completed.

**Tyler Holland** · [Manuscript](Manuscript.md) · [Verification guide](VERIFICATION.md) · [Formal statement](Challenge.lean) · [AI and research contributions](#role-and-authorship)

A **Sidon set** is a set in which each sum of two elements determines a unique unordered pair of summands, including pairs with equal elements. For example, the squares $1,25,49$ cannot all belong to a Sidon set because $1+49=25+25$.

## Result

Let $F(N)$ be the maximum size of a Sidon subset of $\lbrace 1^2,2^2,\ldots,N^2\rbrace$. For all sufficiently large natural numbers $N$,

$$
F(N) \lt N^{1-10^{-120}}.
$$

Plain-text notation: `F(N) < N^(1 - 10^(-120))`.

The exponent saving is tiny but fixed: it does not shrink as $N$ grows. This is the mathematical significance of the result. The proof also establishes the stronger assertion that any subset of the positive roots of size at least the displayed threshold contains four distinct roots whose squares have equal pairwise sums. This covers the convention that only sums of unequal terms count.

Read the [independent statement](Challenge.lean), [proved interface](Solution.lean), [manuscript](Manuscript.md) or [verification guide](VERIFICATION.md).

## Exactly what is checked

The [Comparator configuration](comparator.json) names four declarations in `IndependentPowerAudit`. They have no hypotheses or parameters.

| Declaration | Mathematical content |
| --- | --- |
| `unconditional : Target` | The strict eventual bound on the maximum displayed above. |
| `explicit_bound : Explicit773` | A single threshold works for all $N$ at or above it and every eligible finite set of squares. |
| `no_almost_full : ¬ AlmostFull` | It is false that for each real $\epsilon>0$, eventually $F(N)\ge N^{1-\epsilon}$. Take $\epsilon=10^{-120}$. |
| `four_distinct_roots : RootClaim` | Eventually every $A\subseteq\lbrace 1,\ldots,N\rbrace$ of size **at least** $N^{1-10^{-120}}$ contains pairwise distinct $x,y,u,v$ with $x^2+y^2=u^2+v^2$. |

The [original theorem and its two consequences](Unconditional773/Main.lean) are re-exported by `Solution`. The fourth theorem names the intermediate root result. The [base definitions](Erdos773/IndependentPowerAudit.lean) use the supremum of cardinalities over a finite filtered powerset. [Statement.lean](Unconditional773/Statement.lean) proves that the maximum is attained and that the bound on the maximum is equivalent to the quantified bound. [Checks.lean](Checks.lean) verifies an alternative formulation using sorted pairs and checks that $1+49=25+25$ breaks uniqueness.

## Reproduce the verification

From a fresh copy of this repository, with Git and Elan installed, run the following commands in the project root. Dependency setup requires network access on a new machine; the proof itself does not require an AI service.

```sh
sha256sum --check SHA256SUMS
elan toolchain install leanprover/lean4:v4.37.0-rc1
lake exe cache get
lake build Challenge Solution
lake env lean Checks.lean
```

On a supported Linux environment with bubblewrap and permission to create unprivileged namespaces, run Comparator:

```sh
lake comparator --config comparator.json
```

The [verification guide](VERIFICATION.md) documents pinned dependencies, independent kernel replay, the reported local results and their limitations. These are reproducible verification instructions, not a claim that the current GitHub snapshot has already passed an official registry build.

## Relation to the question

The [public Lean conjecture](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/773.lean#L35-L44) uses exactly the positive roots $1$ through $N$. Its [Sidon predicate](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjecturesForMathlib/Combinatorics/Basic.lean#L57-L60) also allows equal summands, and its [maximum](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjecturesForMathlib/Combinatorics/Basic.lean#L184-L186) uses the same finite optimization. Here membership is written directly in a finset. The comparison with that external statement is by inspection. Its file and proof placeholder are absent from the import graph.

The distinction between a fixed exponent saving and a saving tending to zero matters in additive combinatorics. [Croot, Mao, Pohoata, Sheffer and Yip](https://arxiv.org/pdf/2606.17487v2#page=3) obtained the latter for this family. [Bosio, Riblet and Tarr](https://arxiv.org/pdf/2607.02728v2#page=2) recover the lower bound of order $N^{2/3}$ attributed to Lefmann and Thiele. The [literature comparison](Literature.md) explains the asymptotic improvement and the search limits. The optimal exponent, a usable threshold and the minimization question for arbitrary sets of roots remain outside this result.

No claim of priority is made; the [literature review](Literature.md) explains the search limitations.

## Following the proof

The proof counts equal sums by multiplying a Gaussian integer by a primitive direction and by its conjugate. A first moment from a prime subfamily survives two approximations. The key inputs control correlation with a global quadratic wave and compare products of waves in one common positive model.

| Manuscript | Lean sources |
| --- | --- |
| Sections 1–3 and Q1, reduction and signed completion | [IndependentPowerAudit](Erdos773/IndependentPowerAudit.lean) |
| Q2–Q3, Fourier grids and the bounded cube | [Packet](Unconditional773/Packet.lean), [Cube](Unconditional773/Cube.lean) |
| Q4–Q8, simultaneous replacement, graphs, incidence and global recovery | [Signals](Unconditional773/Signals.lean), [Coupling](Unconditional773/Coupling.lean), [Graph](Unconditional773/Graph.lean), [Lattice](Unconditional773/Lattice.lean), [Recovery](Unconditional773/Recovery.lean), [Inverse](Unconditional773/Inverse.lean) |
| B, the common positive model | [Model](Unconditional773/Model.lean), [Angular](Unconditional773/Angular.lean), [ModelProof](Unconditional773/ModelProof.lean) |

The reduction `power_from_cube` takes three proofs. `Cube.cube_goal`, `Recovery.recovery_goal` and `model_verified` provide them. The only permitted axioms are `propext`, `Classical.choice` and `Quot.sound`. The four deliberate `sorry` declarations belong exclusively to the Challenge.

## Precision notes

- $N$ counts positive roots, so the ambient set is the first $N$ positive squares, not all squares of size at most $N$.
- Both sides of the main inequality are compared in the reals.
- The finite maximum includes the empty set, which always qualifies, including when $N=0$.
- The threshold for sufficiently large $N$ is uniform over admissible sets; no practical numerical threshold is claimed.
- The four intentional `sorry` declarations in `Challenge.lean` specify the target statements. They are not used by the proved Solution declarations.

## Role and authorship

Tyler Holland chose the research problem, set the objective and precise mathematical targets, supplied earlier research materials, and directed the proof obligations and verification requirements. Those materials include a proposed rotation argument and a conditional Lean reduction from the earlier AI-assisted investigation. This repository contains the substantive proof, including that reduction.

OpenAI Codex and AI agents developed the missing mathematical arguments, completed the unconditional proof, formalized it in Lean, ran checks, compared the literature and prepared the consolidated manuscript. Separate AI agents carried out internal formal and mathematical reviews. Codex also prepared the submission edition and its verification materials.

The record does not attribute every earlier idea individually. No independent human peer review or author sign-off on every proof step is claimed. [formalization.yaml](formalization.yaml) records the source relationships, automation details and review status.

## License

The Lean proofs, manuscript and accompanying files are licensed under the [Apache License, Version 2.0](LICENSE) (`Apache-2.0`).
