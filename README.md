# A fixed power saving for Sidon subsets of the squares

A human-directed, substantially AI-assisted mathematical research project addressing [Erdős Problem #773](https://www.erdosproblems.com/773).

**The question:** Can we select a very large subset of the first $N$ positive squares without ever getting the same sum from two different unordered pairs? In particular, can the size of such a subset grow like $N$ raised to an exponent approaching 1?

**The result:** This project presents a Lean-formalized negative answer to the almost-full growth question studied by Alon and Erdős in 1985. The bound has a fixed positive saving in the exponent, ruling out growth of the form $N^{1-o(1)}$. The separate minimization question in Problem #773 remains open in this work.

**Verification status:** The project records successful local Lean 4, Comparator, con-ron and NanoDa checks. All four compared Solution theorems are reported to have no unresolved proof placeholders and to use only the three standard Lean axioms: `propext`, `Classical.choice` and `Quot.sound`. Official registry verification and independent human peer review have not yet been completed.

**Tyler Holland** · [Manuscript](Manuscript.md) · [Verification guide](VERIFICATION.md) · [Formal statement](Challenge.lean) · [Research history](ResearchHistory.md) · [Research contributions](#research-contributions-and-attribution)

A Sidon set is a set in which each sum of two elements determines a unique unordered pair of summands, including pairs with equal elements. For example, the squares $1,25,49$ cannot all belong to a Sidon set because $1+49=25+25$.

## Result

Let $F(N)$ be the maximum size of a Sidon subset of $\{1^2,2^2,\ldots,N^2\}$. For all sufficiently large natural numbers $N$, the formalized result asserts

$$F(N)<N^{1-10^{-120}}.$$

Plain-text notation: `F(N) < N^(1 - 10^(-120))`.

The exponent saving is tiny but fixed: it does not shrink as $N$ grows. This is the mathematical significance of the result. The proof also establishes the stronger assertion that any subset of the positive roots of size at least the displayed threshold contains four distinct roots whose squares have equal pairwise sums. This covers the convention that only sums of unequal terms count.

See the [independent statement](Challenge.lean), [proved interface](Solution.lean), [manuscript](Manuscript.md) and [verification guide](VERIFICATION.md).

## Research contributions and attribution

Tyler Holland initiated and directed this project. His work focused on formulating and selecting research conjectures, investigating finite examples, deciding which mathematical directions to pursue, and establishing the requirements that a successful proof would have to satisfy. The project evolved through several unsuccessful approaches before reaching the final formalization.

### Human contributions — Tyler Holland

- Selected Erdős Problem #773 and established the objective of obtaining a fixed positive saving in the exponent of the square-Sidon extremal function.
- Formulated and pursued conjectural targets, including the doubling bound $S(2N)\leq 1.98S(N)$, the more general fixed-contraction problem, and a fourfold-growth alternative. The [research history](ResearchHistory.md) records these targets and their status.
- Investigated finite square-Sidon examples and used earlier computational experiments to guide the selection and refinement of conjectures.
- Directed investigations into gap-product collisions, modular and structural approaches, rotations, supersaturation and padding constructions, supplying earlier research materials and proposed reductions to subsequent AI-assisted investigations.
- Evaluated progress, redirected investigations when approaches encountered counterexamples or unresolved mathematical obligations, and maintained the distinction between finite computational evidence, conditional results and unconditional proofs.
- Set the formal-verification requirements, including the demand for a complete Lean proof rather than an argument relying on unresolved placeholders or unproved assumptions.
- Assembled the public research repository and took responsibility for maintaining the research record and its attribution. Tyler reports a preliminary review of the final proof in which he did not identify a problem; this was not an independent, line-by-line verification of the mathematical arguments.

### AI contributions — OpenAI Codex and AI research agents

- Investigated mathematical approaches, proposed additional intermediate conjectures and developed the substantive mathematical arguments, including the missing steps needed for the unconditional result.
- Developed the formal Lean 4 implementation and its supporting lemmas, carried out computational experiments, and performed formal verification and internal adversarial mathematical reviews.
- Compared the result with existing mathematical literature and prepared the consolidated manuscript, verification documentation and registry submission package.

The project was human-directed and substantially AI-assisted. Tyler's contribution includes conjecture formulation and research decisions, not merely selection of a problem. The final proof development and formalization were predominantly AI-led. The record does not establish individual attribution for every earlier mathematical idea, and it does not claim that every conjecture investigated originated independently with Tyler or that he personally developed or verified every step of the final proof.

The original research objectives, unsuccessful directions and verification requirements are documented in [ResearchHistory.md](ResearchHistory.md). The source relationships, automation details and review status are recorded in [formalization.yaml](formalization.yaml). Independent human peer review remains outstanding.

## Exactly what is checked

The Comparator configuration names four declarations in `IndependentPowerAudit`. They have no hypotheses or parameters.

| Declaration | Mathematical content |
| --- | --- |
| `unconditional : Target` | The strict eventual bound on the maximum displayed above. |
| `explicit_bound : Explicit773` | A single threshold works for all $N$ at or above it and every eligible finite set of squares. |
| `no_almost_full : ¬ AlmostFull` | It is false that for each real $\epsilon>0$, eventually $F(N)\geq N^{1-\epsilon}$. Take $\epsilon=10^{-120}$. |
| `four_distinct_roots : RootClaim` | Eventually every $A\subseteq\{1,\ldots,N\}$ of size at least $N^{1-10^{-120}}$ contains pairwise distinct $x,y,u,v$ with $x^2+y^2=u^2+v^2$. |

The original theorem and its two consequences are re-exported by `Solution`. The fourth theorem names the intermediate root result. The base definitions use the supremum of cardinalities over a finite filtered powerset. `Statement.lean` proves that the maximum is attained and that the bound on the maximum is equivalent to the quantified bound. `Checks.lean` verifies an alternative formulation using sorted pairs and checks that $1+49=25+25$ breaks uniqueness.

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

The public Lean conjecture uses exactly the positive roots $1$ through $N$. Its Sidon predicate also allows equal summands, and its maximum uses the same finite optimization. Here membership is written directly in a finset. The comparison with that external statement is by inspection. Its file and proof placeholder are absent from the import graph.

The distinction between a fixed exponent saving and a saving tending to zero matters in additive combinatorics. Croot, Mao, Pohoata, Sheffer and Yip obtained the latter for this family. Bosio, Riblet and Tarr recover the lower bound of order $N^{2/3}$ attributed to Lefmann and Thiele. The [literature comparison](Literature.md) explains the asymptotic improvement and the search limits. The optimal exponent, a usable threshold and the minimization question for arbitrary sets of roots remain outside this result.

No claim of priority is made; the literature review explains the search limitations.

## Following the proof

The proof counts equal sums by multiplying a Gaussian integer by a primitive direction and by its conjugate. A first moment from a prime subfamily survives two approximations. The key inputs control correlation with a global quadratic wave and compare products of waves in one common positive model.

| Manuscript | Lean sources |
| --- | --- |
| Sections 1–3 and Q1, reduction and signed completion | `IndependentPowerAudit` |
| Q2–Q3, Fourier grids and the bounded cube | `Packet`, `Cube` |
| Q4–Q8, simultaneous replacement, graphs, incidence and global recovery | `Signals`, `Coupling`, `Graph`, `Lattice`, `Recovery`, `Inverse` |
| B, the common positive model | `Model`, `Angular`, `ModelProof` |

The reduction `power_from_cube` takes three proofs. `Cube.cube_goal`, `Recovery.recovery_goal` and `model_verified` provide them. The only permitted axioms are `propext`, `Classical.choice` and `Quot.sound`. The four deliberate `sorry` declarations belong exclusively to the Challenge.

## Precision notes

- $N$ counts positive roots, so the ambient set is the first $N$ positive squares, not all squares of size at most $N$.
- Both sides of the main inequality are compared in the reals.
- The finite maximum includes the empty set, which always qualifies, including when $N=0$.
- The threshold for sufficiently large $N$ is uniform over admissible sets; no practical numerical threshold is claimed.
- The four intentional `sorry` declarations in `Challenge.lean` specify the target statements. They are not used by the proved Solution declarations.

## License

The Lean proofs, manuscript and accompanying files are licensed under the [Apache License, Version 2.0](LICENSE) (Apache-2.0).
