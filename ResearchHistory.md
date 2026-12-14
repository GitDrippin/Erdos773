# Research history — Erdős Problem #773

**Tyler Holland · Independent mathematical research with AI assistance**

[README](README.md) · [Manuscript](Manuscript.md) · [Formal statement](Challenge.lean) · [Verification](VERIFICATION.md)

This is a retrospective account of the main research directions I pursued, the conjectures that motivated them, and the obstacles that led to changes in approach. It supplements the project README rather than serving as a contemporaneous research notebook.

## Research objective

Let $S(N)$ be the largest cardinality of a set $A\subseteq\{1,\ldots,N\}$ for which all sums $a^2+b^2$, with $a,b\in A$ and $a\leq b$, are distinct. The manuscript denotes the same extremal function by $F(N)$.

My objective was to establish a bound of the form

$$S(N)\leq C N^{1-\eta}$$

for some constants $C,\eta>0$. A fixed saving in the exponent would rule out almost-full growth $N^{1-o(1)}$. I wanted an unconditional asymptotic result, rather than a stronger bound over a finite range.

## Research directions

### 1. Finite examples and computational exploration

I constructed square-Sidon sets by hand and wrote computational programs to investigate their extremal behavior. The earlier notes include the reported values $S(59)=29$, $S(108)=44$, $S(118)=47$ and $S(125)=49$, along with bounds for larger instances. These observations motivated conjectures about the growth of $S(N)$.

**Outcome:** The finite investigations and structural arguments suggested possible directions but did not yield an asymptotic power saving. The historical numerical values are not independently certified by this document.

### 2. The doubling conjecture

I formulated the conjecture

$$S(2N)\leq 1.98S(N)$$

for all sufficiently large $N$, and subsequently broadened the target to any fixed contraction factor strictly below $2$. Iterating the original conjectured inequality would give

$$S(N)=O(N^{\log_2(1.98)}),\qquad \log_2(1.98)\approx0.9855.$$

This provided a concrete route from a local growth inequality to the desired asymptotic bound.

**Outcome:** The investigation reported finite-range and infinitely-often savings, but did not establish uniform contraction at arbitrarily large scales.

### 3. Fourfold growth

I proposed a weaker alternative to contraction at every doubling step:

$$S(4N)\leq (4-\varepsilon)S(N),\qquad \varepsilon>0.$$

A uniform eventual inequality of this form would also imply a fixed power saving.

**Outcome:** Parity decomposition and disjoint difference-set arguments did not establish the required contraction. The conjecture remained unproved by these approaches.

### 4. Gap-product collisions

I shifted the investigation toward forcing repeated differences of squares. For a positive integer gap $h$, define

$$D_h(A)=\{h(2a+h):a,a+h\in A\}.$$

The identity $(a+h)^2-a^2=h(2a+h)$ expresses square-difference uniqueness as a disjointness problem for the product sets $D_h(A)$. I pursued the question of whether a sufficiently large set of roots, such as one of size at least $N^{0.99}$ for large $N$, must contain a collision.

**Outcome:** The AI-assisted investigation produced collision parametrizations and short-gap packing estimates, but the required global collision inequality remained open in this approach.

### 5. Modular restrictions and parity

I investigated whether residue classes, modular difference counts and parity restrictions could force a fixed loss in the size of a square-Sidon set.

**Outcome:** The research reports identified limitations of coarse modular pair-count arguments. Those constraints alone could accommodate almost-full asymptotic growth. I redirected the investigation toward finer collision structure.

### 6. Rational rotations and packing

I directed investigations into rotated root pairs, short windows and rational transformations as possible mechanisms for forcing equal sums of squares.

**Outcome:** A proposed two-window density claim encountered a counterexample. More general packing and rotation-discrepancy estimates remained unresolved, but rotation structure was retained as a possible ingredient in a later proof.

### 7. Supersaturation and additive energy

I pursued a more direct collision-counting approach, asking which inequalities would suffice for a power saving and which mathematical steps remained missing. One sufficient estimate developed during the AI-assisted investigation was

$$\operatorname{Coll}(A)\geq c\frac{|A|^4}{N^2}-2|A|^2N^{-\kappa},$$

for some $c,\kappa>0$, where $\operatorname{Coll}(A)$ counts nontrivial square-sum collisions, including configurations with three distinct roots. For a square-Sidon set, the collision count is zero, so this estimate would imply an exponent saving of $\kappa/2$.

**Outcome:** Partial estimates were reported for structured sets, but the error terms could not be controlled for arbitrary subsets. The displayed estimate was a sufficient target, not an established result or a conjecture attributed solely to me.

### 8. Mixed energy, incidence and completion

I pursued the remaining collision and completion inequalities, including shared completion fibers, translated averages and correlations between root pairs. I requested counterexamples to proposed shortcuts and identification of the precise missing steps.

**Outcome:** Signed-correlation and rotation-discrepancy estimates remained unresolved. A Jensen/identity-budget approach failed, and the inequality referred to as `LI5_gap_box` in the research reports was not proved.

### 9. Padding constructions and conditional formalization

I investigated whether padding constructions could reduce the problem to a more tractable bound while controlling mixed collisions. I distinguished conditional Lean reductions from unconditional proofs of the target.

**Outcome:** The AI-assisted work reported a conditional bound of the form

$$F(H)=O_\epsilon(H^{599/600+\epsilon}).$$

The necessary construction, mixed-collision estimates and asymptotic obligations were not all established. This did not resolve the original question.

### 10. Direct power saving through Gaussian-integer rotations

The investigation eventually moved toward a direct power-saving argument. I carried forward earlier research directions and reductions, maintained the unconditional target, and required a complete Lean proof with reproducible verification. Codex and other AI research agents developed the mathematical arguments needed to complete this approach and generated the Lean implementation.

**Outcome:** The resulting formalization establishes the bound

$$F(N)<N^{1-10^{-120}}$$

for all sufficiently large $N$. The proof uses Gaussian-integer rotations, a prime-direction first moment, Fourier and recovery arguments, and a common positive model. See the [manuscript](Manuscript.md) and [Solution.lean](Solution.lean) for the exact result.

The theorem addresses the almost-full-growth question, not the separate minimization question in Erdős Problem #773.

## Contributions and research record

My contributions included selecting the problem, constructing examples, writing computational programs, formulating and refining conjectures, researching possible techniques, reviewing intermediate findings, selecting research directions and setting the standards for an unconditional formal proof. I used the outcomes of earlier investigations to decide which approaches to continue and which to abandon.

OpenAI Codex and other AI research agents developed most of the detailed mathematical proofs, calculations and supporting lemmas, including the arguments establishing the final theorem. They also contributed intermediate conjectures, generated the Lean proof code, performed automated checks and internal reviews, and prepared the manuscript and supporting documentation. I reviewed the final mathematical arguments and understand how they establish the fixed power saving and connect to the earlier research directions. This understanding is distinct from independently reconstructing or verifying every step of the proof.

This account draws on earlier computational notes, research conversations, the doubling research note (`square-sidon-doubling.pdf`), the square-Sidon research reports (including `Erdos_773_Round10_Complete_Report.txt`), and conditional Lean progress reports. Some of these background materials are not included in the repository. Original notes and dated records should be retained as supporting evidence. This retrospective does not establish priority or individual attribution for every intermediate idea.

## Verification and scope

The repository records local Lean, Comparator, con-ron and NanoDa checks. The submitted [commit `37b898e`](https://github.com/GitDrippin/Erdos773/commit/37b898e0a3dbe7a980238dcd5eaa862a5f6989eb) also passed [Palomar mechanical verification](https://github.com/PalomarRegistry/PalomarSubmission/actions/runs/49031862946) for the four selected declarations. Verification applies to that commit; subsequent revisions are distinct.

Unproved approaches in this history are not necessarily false, and conditional results are not presented as unconditional theorems. Independent human peer review and confirmation of novelty remain outstanding.

For the current mathematical statements, source attribution and reproduction instructions, see [Challenge.lean](Challenge.lean), [formalization.yaml](formalization.yaml) and [VERIFICATION.md](VERIFICATION.md).
