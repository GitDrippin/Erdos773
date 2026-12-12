# Research history — Erdős Problem #773

**Project lead and human contributor:** Tyler Holland  
**AI-assisted proof development:** OpenAI Codex and AI research agents  
**Retrospective compiled:** December 12, 2026

This document records the evolution of the square-Sidon investigation, including conjectural targets, discarded approaches and the transition from conditional reductions to the current Lean-formalized result. It is a retrospective assembled from earlier research conversations and reports, rather than a contemporaneous laboratory notebook. Dates refer to documented research checkpoints and are not necessarily dates of first discovery.

The research was human-directed and substantially AI-assisted. Tyler reports formulating and refining research conjectures and directing the investigation. Where the record establishes only that Tyler selected, supplied or requested a target, rather than independently originated its precise statement, the description below preserves that distinction. AI-assisted derivations, intermediate results and formal proofs are not represented as independently human-authored mathematics.

## 1. Research objective and notation

Let $S(N)$ be the largest cardinality of a set $A\subseteq\{1,\ldots,N\}$ such that the sums $a^2+b^2$, taken over $a,b\in A$ with $a\leq b$, are all distinct. This is the same extremal function denoted by $F(N)$ in the current manuscript.

The original research objective was to find a fixed power saving:

$$S(N)\leq C N^{1-\eta}$$

for some constants $C>0$ and $\eta>0$. Such a bound would rule out almost-full growth $N^{1-o(1)}$.

Tyler selected this objective and repeatedly redirected the project toward an unconditional asymptotic result rather than treating stronger finite computations or a conditional bound as a resolution.

## 2. Chronological research log

### Direction 1 — Finite computation and structural extension (by November 23–26)

**Question.** Can finite examples and structural properties of maximal square-Sidon sets expose a general mechanism preventing almost-linear growth?

**Human role.** Tyler supplied and investigated finite instances, reported computed bounds, and used these observations to motivate an asymptotic conjecture. The project record includes the reported values $S(59)=29$, $S(108)=44$, $S(118)=47$ and $S(125)=49$, along with lower and upper bounds at larger scales. These historical numerical results are not independently reproduced or certified by this document.

**Outcome.** AI-assisted structural arguments and finite investigations produced partial progress. No general power-saving upper bound followed. Finite evidence alone was insufficient to control every sufficiently large $N$.

### Direction 2 — The 1.98 doubling conjecture (November 26–28)

**Conjectural target.**

$$S(2N)\leq 1.98S(N)$$

for all sufficiently large $N$, or a suitable cumulative contraction across successive doubling scales.

**Human role.** Tyler formulated and prioritized the specific $1.98$ target, then broadened the goal to any constant strictly below $2$. He continued to request an argument valid at arbitrarily large scales rather than additional finite examples.

**Why this was promising.** A uniform eventual doubling inequality with factor $1.98$ would imply $S(N)=O(N^{\log_2(1.98)})$, where $\log_2(1.98)\approx0.9855$.

**Outcome.** The November 26 doubling note reported bounds across a very large but finite range of scales and weaker savings at infinitely many scales. It explicitly left the extension to all arbitrarily large scales unresolved. The direct fixed-contraction conjecture was not proved by that approach.

### Direction 3 — Fourfold growth and alternative contraction targets (by November 28)

**Conjectural target.**

$$S(4N)\leq(4-\varepsilon)S(N),\qquad\varepsilon>0.$$

**Human role.** Tyler supplied a weaker alternative to demanding contraction at every individual doubling step. He directed research toward any fixed growth loss that would imply a power-saving exponent.

**Outcome.** The fourfold inequality would be sufficient, but no uniform contraction was established in the earlier research. Parity decomposition and disjoint difference-set arguments did not yield the required saving. This direction remained unproved rather than being established false.

### Direction 4 — Gap-product collision forcing (November 26–28)

**Conjectural target.** A sufficiently large set of roots, for example one with $|A|\geq N^{0.99}$ for large $N$, must contain a nontrivial collision among differences of squares.

**Research direction.** For a positive gap $h$, write

$$D_h(A)=\{h(2a+h):a,a+h\in A\}.$$

The identity $(a+h)^2-a^2=h(2a+h)$ transforms square-difference uniqueness into a disjointness problem for these product sets.

**Human role.** Tyler proposed and pursued the gap-product direction and the large-set collision target, requesting short-gap bounds, collision mechanisms and explicit tests of the remaining inequalities.

**Outcome.** AI-assisted work developed collision parametrizations and short-gap packing estimates. The needed global collision-forcing inequality was not established for arbitrary sets of roots. The exact identity and useful intermediate bounds were retained; the incomplete route was not treated as a proof.

### Direction 5 — Modular sieves and parity-based decomposition (November 26–28)

**Research question.** Can residue classes, modular difference counts and parity restrictions force a fixed loss in the size of square-Sidon sets?

**Human role.** Tyler directed further investigation of modular and structural constraints and subsequently requested that the work move beyond improvements to finite modular thresholds.

**Outcome.** The November 28 report recorded a limitation of coarse modular pair-count arguments: they could accommodate sets of almost-full asymptotic size. Parity-based decomposition likewise did not establish a fixed contraction. This motivated a transition from pooled constraints to finer individual collision structure. The reported method barriers belong to the AI-assisted research, not to an independently established human proof.

### Direction 6 — Rational rotations, windows and packing (by November 28)

**Research question.** Can a density or packing theorem for rotated root pairs force equal sums of squares, particularly through short windows and rational transformations?

**Human role.** Tyler directed the investigation of rotation and window-based methods and requested explicit counterexamples and the strongest valid packing ranges. Earlier proposed rotation arguments were carried forward as research material.

**Outcome.** An attempted two-window density claim encountered a counterexample in the AI-assisted investigation. More general rotation-discrepancy and packing estimates remained unresolved. The specific unsuccessful claim was abandoned, but rotation structure was retained as a potentially useful ingredient for later research.

### Direction 7 — Supersaturation and additive-energy estimates (November 28)

**Conjectural target.** One sufficient collision-counting estimate recorded in the research report was

$$\operatorname{Coll}(A)\geq c\frac{|A|^4}{N^2}-2|A|^2N^{-\kappa},$$

for some $c,\kappa>0$, where $\operatorname{Coll}(A)$ counts nontrivial square-sum collisions, including those involving three distinct roots.

**Human role.** Tyler directed the project toward explicit collision-counting inequalities, requested identification of the first missing inequality, and supplied further targets and restrictions for the continuing research. The exact displayed supersaturation formulation was developed in the AI-assisted investigation; its independent individual origin is not established.

**Why this was promising.** For a square-Sidon set, $\operatorname{Coll}(A)=0$, so the estimate would give a fixed exponent saving of $\kappa/2$.

**Outcome.** AI-assisted research obtained partial counting estimates for structured sets, but the error terms were not controlled for arbitrary subsets. The global supersaturation conjecture remained unproved at the November 28 checkpoint.

### Direction 8 — Mixed energy, incidence and missing endpoints (late November–December 3)

**Research question.** Can partial configurations be completed into genuine four-root collisions by controlling shared completion fibers, translated averages, and correlations between root pairs?

**Human role.** Tyler continued to direct the work toward the unresolved collision and completion inequalities, asking that partial results be tested against counterexamples and that remaining obligations be identified explicitly.

**Outcome.** The archived research reported unresolved signed-correlation and rotation-discrepancy estimates. Certain proposed shortcuts, including a Jensen/identity-budget argument, failed. By December 3, the missing `LI5_gap_box` inequality remained unproved. These were limitations of particular proof routes, not disproofs of the original fixed-power-saving objective.

### Direction 9 — Padding and conditional Lean reduction (December 3)

**Research question.** Can a padding construction or a suitable reduction convert the core collision problem into a tractable power-saving bound while controlling mixed collisions?

**Human role.** Tyler pursued the padding direction, requested further testing, and insisted on separating a conditional Lean reduction from an unconditional solution. Earlier proposed arguments and reductions were supplied to the final research effort.

**Outcome.** AI-assisted work reported a conditional bound of the form $F(H)=O_\epsilon(H^{599/600+\epsilon})$. The construction, background cardinality, mixed-collision estimates and asymptotic obligations were not fully established at that checkpoint. Passing sample checks or formalizing a reduction with assumptions did not close the main theorem. The incomplete result was not represented as an unconditional solution.

### Direction 10 — Final Gaussian-integer approach and unconditional formalization (by December 12)

**Target.** Establish any fixed positive saving, ultimately expressed in the submitted proof as

$$F(N)<N^{1-10^{-120}}$$

for all sufficiently large $N$.

**Human role.** Tyler established the research objective, carried earlier investigations and proposed reductions into the final effort, directed the proof obligations, and required a complete formal proof with reproducible verification rather than unresolved placeholders. He prepared the repository for public scrutiny.

**AI role.** Codex and AI research agents developed the missing mathematical arguments, completed the unconditional proof and its Lean formalization, ran the recorded checks, conducted internal reviews and consolidated the manuscript. The final proof uses Gaussian-integer rotations, a prime-direction first moment, Fourier and recovery arguments, and a common positive model. The detailed mathematical proof development was predominantly AI-led.

**Outcome.** The current repository reports successful local Lean, Comparator, con-ron and NanoDa checks for the four compared Solution theorems, using only the three standard Lean axioms. This is a reported local verification result, not a claim of completed official registry verification or independent human peer review. The result addresses the almost-full-growth question, not the separate minimization question in Erdős #773.

## 3. What the earlier failures established

The value of this research history is not that every conjecture was correct or that every attempted method was original. It records the progression from a concrete growth conjecture to weaker sufficient targets, increasingly precise collision-counting problems and ultimately the formalized result.

The earlier efforts encountered different kinds of obstacles:

- Finite computational evidence did not imply an asymptotic theorem.
- Certain coarse modular and structural methods encountered documented method barriers.
- Some proposed intermediate claims encountered counterexamples.
- Other directions depended on mathematical inequalities that had not been proved.
- Conditional Lean reductions did not constitute an unconditional proof of the target.

An inability to complete a Lean formalization is not by itself a mathematical disproof. Unproved conjectures and disproved intermediate claims are distinguished throughout this log.

## 4. Attribution and evidence

The principal human contributions recorded here are problem selection, conjecture formulation and refinement, computational investigation, research direction, selection of sufficient targets, decisions to redirect unsuccessful investigations, and definition of verification standards. The substantive development of the final proof, the Lean implementation, automated testing and internal reviews were predominantly AI-led.

Tyler reports a preliminary review of the completed proof without identifying an issue; he does not claim to have personally reconstructed or independently checked all of its arguments.

This chronology is based on available project records, including:

- November 23–28 research conversations and earlier finite-computation notes.
- *How often can doubling force a saving for Sidon subsets of squares?* (research note, November 26, 2026; archived as `square-sidon-doubling.pdf`).
- *Erdős Problem 773: research report on square-Sidon sets* (November 28, 2026).
- `Erdos_773_Round10_Complete_Report.txt` (November 28, 2026), including earlier checkpoints and the final supplement.
- December 3 research conversations and conditional Lean progress reports.
- December 12 repository documentation, including [README.md](README.md), [Manuscript.md](Manuscript.md), [VERIFICATION.md](VERIFICATION.md) and [formalization.yaml](formalization.yaml).

The historical research reports and conversations are background records; the current repository may not contain all of them. The chronology does not establish independent priority, novelty of each conjecture, or exact individual authorship of every intermediate idea. Where available, dated notes and original research messages should be retained as supporting evidence.

For the exact current mathematical claims and reproducible verification procedure, see [Challenge.lean](Challenge.lean), [Solution.lean](Solution.lean) and [VERIFICATION.md](VERIFICATION.md). Independent human peer review remains outstanding.
