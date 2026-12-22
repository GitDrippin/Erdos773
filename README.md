# A fixed power saving for Sidon subsets of the squares

**Tyler Holland · Independent mathematical research with AI assistance**

[![Palomar](https://data.palomar-registry.org/badges/PALOMAR-2026-12-15-000029.svg)](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-15-000029)

[Manuscript](Manuscript.md) · [Formal statement](Challenge.lean) · [Lean proof](Solution.lean) · [Verification](VERIFICATION.md) · [Research history](ResearchHistory.md) · [Literature](Literature.md)

This repository contains a Lean 4 proof of a negative answer to the almost-full-growth question in [Erdős Problem #773](https://www.erdosproblems.com/773), together with the mathematical manuscript and a record of the investigation. I initiated and directed the project, using finite examples and computational experiments to formulate conjectures and select research directions. AI tools developed the detailed proof and its formalization, as described below.

## Main result

A Sidon set is a set in which each sum of two elements determines a unique unordered pair of summands, allowing equal summands. For instance, the squares $1,25,49$ cannot all belong to a Sidon set, since $1+49=25+25$.

Let $F(N)$ be the largest cardinality of a Sidon subset of $\{1^2,2^2,\ldots,N^2\}$. The almost-full-growth question asks whether, for every $\epsilon>0$, the inequality $F(N)\geq N^{1-\epsilon}$ holds for all sufficiently large $N$.

**Theorem.** For all sufficiently large natural numbers $N$,

$$F(N)<N^{1-10^{-120}}.$$

Plain-text notation: `F(N) < N^(1 - 10^(-120))`.

The exponent saving is small but fixed, so the bound rules out the almost-full-growth assertion. In fact, the proof establishes a stronger collision statement: for all sufficiently large $N$, every $A\subseteq\{1,\ldots,N\}$ with $|A|\geq N^{1-10^{-120}}$ contains four pairwise distinct elements $x,y,u,v$ satisfying

$$x^2+y^2=u^2+v^2.$$

This also covers the convention in which only sums of distinct elements are considered. The separate minimization question in Erdős #773, the optimal growth exponent and a practical numerical threshold remain outside the scope of this result.

## Research process and contributions

I began by constructing square-Sidon sets by hand and writing computational programs to investigate their growth. One question that emerged from these experiments was whether the extremal function could satisfy a uniform contraction under doubling. In my earlier notes, I wrote $S(N)$ for the same function denoted by $F(N)$ here. A specific conjecture I formulated was

$$S(2N)\leq 1.98S(N)$$

for all sufficiently large $N$. Iterating such a bound would give $S(N)=O(N^{\log_2(1.98)})$, with $\log_2(1.98)\approx0.9855$. This would have been enough to obtain a fixed power saving. I also explored weaker contraction targets, including $S(4N)\leq(4-\varepsilon)S(N)$ for some fixed $\varepsilon>0$.

When these approaches did not yield a uniform asymptotic bound, I shifted the investigation toward forcing collisions among differences of squares. I searched the literature and online mathematical resources for useful techniques, proposed and pursued the gap-product direction, and directed further investigations involving modular restrictions, rotations, collision-counting estimates and padding constructions. I used intermediate results and counterexamples to decide which directions to continue or abandon. I reviewed arguments, identified errors in some earlier attempts and proposed refinements. The original doubling and fourfold conjectures were not established by this work.

The project eventually moved toward a direct power-saving argument using Gaussian-integer rotations. Throughout the investigation, I required an unconditional proof and distinguished computational evidence and conditional Lean reductions from a complete theorem. I have been studying the final mathematical arguments and assembled this repository so that others can examine the result and its provenance.

### AI assistance

I worked closely with OpenAI Codex throughout the investigation, collaboratively developing and refining mathematical arguments. I filled roughly 30 pages with handwritten proof attempts and calculations, explored alternative approaches, and examined intermediate arguments. I proposed the gap-product approach, identified errors in earlier attempts and suggested corrections. I worked through the final unconditional proof alongside Codex as it and other AI agents developed the argument. Codex handled most of the Lean 4 formalization.

The agents carried out computational checks, formal verification and internal mathematical reviews, and prepared the manuscript and supporting documentation for the repository. The record does not establish the individual origin of every intermediate mathematical idea. My study of the final arguments is not an independent, line-by-line verification of the proof.

The [research history](ResearchHistory.md) documents the conjectures, unsuccessful approaches and changes in direction in greater detail. The [formalization metadata](formalization.yaml) records the source relationships, automation methods and review status. Independent human peer review remains outstanding.

## Proof overview

The proof counts equal sums of squares by multiplying a Gaussian integer by a primitive Gaussian direction and by its conjugate. Both products have the same norm. The difficulty is showing that a sufficiently large arbitrary set of positive roots contains all four coordinates of a nondegenerate configuration.

A first-moment estimate from a prime subfamily, a quantitative inverse estimate for correlation with quadratic waves, and a common positive model for products of such waves are combined to establish the required collision. The [manuscript](Manuscript.md) gives the mathematical argument, and the Lean source is organized as follows:

| Manuscript | Lean modules |
| --- | --- |
| Sections 1–3 and Q1: reduction and signed completion | `IndependentPowerAudit` |
| Q2–Q3: Fourier grids and bounded cube | `Packet`, `Cube` |
| Q4–Q8: simultaneous replacement, graphs, incidence and global recovery | `Signals`, `Coupling`, `Graph`, `Lattice`, `Recovery`, `Inverse` |
| Appendix B: common positive model | `Model`, `Angular`, `ModelProof` |

The main theorem in [Unconditional773/Main.lean](Unconditional773/Main.lean) is obtained from the reduction `power_from_cube` by supplying `Cube.cube_goal`, `Recovery.recovery_goal` and `model_verified`.

## Formal statements and verification

[Challenge.lean](Challenge.lean) states the mathematical targets independently of the proof. [Solution.lean](Solution.lean) exposes the proved declarations, all in the namespace `IndependentPowerAudit`. The [Comparator configuration](comparator.json) selects four closed theorem statements:

| Declaration | Statement |
| --- | --- |
| `unconditional : Target` | The strict eventual upper bound on $F(N)$. |
| `explicit_bound : Explicit773` | A uniform threshold for the corresponding bound on every admissible finite set. |
| `no_almost_full : ¬ AlmostFull` | The negation of the almost-full-growth assertion. |
| `four_distinct_roots : RootClaim` | The stronger four-distinct-root collision theorem. |

The definitions use the finite maximum of cardinalities over admissible subsets. `Statement.lean` proves that this maximum is attained and that the maximum bound is equivalent to the uniform finite-set bound. `Checks.lean` independently checks an alternative sorted-pair formulation and elementary examples.

The four intentional `sorry` declarations in `Challenge.lean` specify the targets for comparison; they are not imported by the Solution proofs. The permitted axioms are `propext`, `Classical.choice` and `Quot.sound`. The [verification guide](VERIFICATION.md) documents the local Lean, Comparator, con-ron and NanoDa checks, the pinned dependencies and instructions for independent replay.

The result was registered in the [Palomar Registry](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-15-000029&version=1) on December 15, 2026, as `PALOMAR-2026-12-15-000029 v1`.

All four selected declarations passed mechanical verification through Comparator, Lean's kernel and the independent kernels con-ron and NanoDa. The automated editorial review identified no problems.

The registration is tied to the immutable [commit `37b898e`](https://github.com/GitDrippin/Erdos773/commit/37b898e0a3dbe7a980238dcd5eaa862a5f6989eb). Subsequent changes to this repository have been limited to documentation and checksums.

Independent human peer review and confirmation of novelty remain outstanding.

### Reproduce the build

From a fresh copy of the repository, with Git, Elan and GNU coreutils installed, run the following commands from the project root. Fetching dependencies requires network access; checking the proof does not require an AI service.

```sh
sha256sum --check SHA256SUMS
elan toolchain install leanprover/lean4:v4.37.0-rc1
lake exe cache get
lake build Challenge Solution
lake env lean Checks.lean
```

On a supported Linux environment with bubblewrap and permission to create unprivileged namespaces, run:

```sh
lake comparator --config comparator.json
```

## Relation to earlier work

The [literature comparison](Literature.md) discusses the question studied by Alon and Erdős in 1985, the upper bounds of Croot, Mao, Pohoata, Sheffer and Yip with an exponent saving tending to zero, and the lower bound of order $N^{2/3}$ attributed to Lefmann and Thiele in the work of Bosio, Riblet and Tarr. The improvement asserted here is asymptotic: the saving in the exponent is a fixed positive constant. No claim of priority is made.

The comparison with the external Lean conjecture is by inspection. Both formulations count the first $N$ positive squares and permit equal summands. The external conjecture and its proof placeholder are absent from the import graph.

## License

The Lean sources, manuscript and accompanying documentation are licensed under the [Apache License, Version 2.0](LICENSE).
