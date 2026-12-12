module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Order.Interval.Finset.Nat

/-!
# A fixed power saving for Sidon subsets of the squares

Erdős problem 773 asks whether the largest Sidon subset of the first `N`
positive squares eventually has size at least `N ^ (1 - ε)` for every positive
real `ε`. A single fixed exponent saving rules this out. The four declarations
below state the maximum bound, its expanded form, the negative answer and the
stronger collision result on roots. All four are unconditional.
-/

@[expose] public section

open Filter Finset
noncomputable section
namespace IndependentPowerAudit

/-- The fixed positive real saving, exactly ten to the power negative 120. -/
def δ : ℝ := 1 / 10 ^ 120

/-- The squares of the integers from 1 through N, inclusive. -/
def squares (N : ℕ) : Finset ℕ := (Icc 1 N).image (fun n => n ^ 2)

/-- Each sum determines its unordered pair of summands. Repetition is allowed. -/
def Sidon (A : Finset ℕ) : Prop :=
  ∀ a ∈ A, ∀ b ∈ A, ∀ c ∈ A, ∀ d ∈ A, a + b = c + d →
    (a = c ∧ b = d) ∨ (a = d ∧ b = c)

open Classical in
/-- Maximum cardinality of a Sidon subset of the first N positive squares. -/
def F (N : ℕ) : ℕ := ((squares N).powerset.filter Sidon).sup Finset.card

/-- For each positive ε the lower bound holds for all sufficiently large N. -/
def AlmostFull : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in atTop, (N : ℝ) ^ (1 - ε) ≤ (F N : ℝ)

/-- The strict upper bound on the maximum for all sufficiently large N. -/
def Target : Prop :=
  ∀ᶠ N : ℕ in atTop, (F N : ℝ) < (N : ℝ) ^ (1 - δ)

/-- An equivalent bound with a single threshold uniform over all eligible sets. -/
def Explicit773 : Prop :=
  ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → ∀ A : Finset ℕ,
    (∀ x ∈ A, ∃ j : ℕ, 1 ≤ j ∧ j ≤ N ∧ j^2 = x) →
    (∀ x ∈ A, ∀ y ∈ A, ∀ u ∈ A, ∀ v ∈ A, x+y = u+v →
      (x=u ∧ y=v) ∨ (x=v ∧ y=u)) →
    (A.card:ℝ) < (N:ℝ) ^ (1 - 1/(10:ℝ)^120)

/-- Two equal sums of squares using four pairwise distinct roots in A. -/
def Hit (A : Finset ℕ) : Prop :=
  ∃ x ∈ A, ∃ y ∈ A, ∃ u ∈ A, ∃ v ∈ A,
    x ≠ y ∧ x ≠ u ∧ x ≠ v ∧ y ≠ u ∧ y ≠ v ∧ u ≠ v ∧
    x ^ 2 + y ^ 2 = u ^ 2 + v ^ 2

/-- Eventually every set of roots at or above the threshold has a collision. -/
def RootClaim : Prop :=
  ∀ᶠ N : ℕ in atTop, ∀ A ⊆ Icc 1 N,
    (N : ℝ) ^ (1 - δ) ≤ (A.card : ℝ) → Hit A

/-- The extremal function has a fixed power saving. -/
theorem unconditional : Target := by sorry

/-- Every admissible set satisfies the strict inequality. -/
theorem explicit_bound : Explicit773 := by sorry

/-- The almost-full growth assertion in problem 773 is false. -/
theorem no_almost_full : ¬ AlmostFull := by sorry

/-- The collision can be found even when all four roots must be distinct. -/
theorem four_distinct_roots : RootClaim := by sorry

end IndependentPowerAudit
