module

public import Mathlib.NumberTheory.LSeries.WeakPNT
public import Mathlib.NumberTheory.SumTwoSquares
public import Mathlib.NumberTheory.Harmonic.Bounds
public import Mathlib.Combinatorics.Pigeonhole
public import Mathlib.RingTheory.Coprime.Lemmas
public import Mathlib.RingTheory.RootsOfUnity.Complex
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.Int.Interval
public import Mathlib.Analysis.Convex.Combination
public import Mathlib.NumberTheory.ArithmeticFunction.Misc
public import Mathlib.Data.Nat.Totient
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Analysis.InnerProductSpace.Projection.Minimal
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Algebra.Order.Round
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
The extremal problem and its reduction to three estimates.
Unconditional773.Main supplies the proofs of the estimates.
-/

open Filter Finset
noncomputable section
namespace IndependentPowerAudit

def δ : ℝ := 1 / 10 ^ 120

def squares (N : ℕ) : Finset ℕ := (Icc 1 N).image (fun n => n ^ 2)

def Sidon (A : Finset ℕ) : Prop :=
  ∀ a ∈ A, ∀ b ∈ A, ∀ c ∈ A, ∀ d ∈ A, a + b = c + d →
    (a = c ∧ b = d) ∨ (a = d ∧ b = c)

open Classical in
def F (N : ℕ) : ℕ := ((squares N).powerset.filter Sidon).sup Finset.card

def AlmostFull : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in atTop, (N : ℝ) ^ (1 - ε) ≤ (F N : ℝ)

def Target : Prop :=
  ∀ᶠ N : ℕ in atTop, (F N : ℝ) < (N : ℝ) ^ (1 - δ)

/-- The pair of summands may have equal entries. There is no distinctness premise. -/
def Explicit773 : Prop :=
  ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → ∀ A : Finset ℕ,
    (∀ x ∈ A, ∃ j : ℕ, 1 ≤ j ∧ j ≤ N ∧ j^2 = x) →
    (∀ x ∈ A, ∀ y ∈ A, ∀ u ∈ A, ∀ v ∈ A, x+y = u+v →
      (x=u ∧ y=v) ∨ (x=v ∧ y=u)) →
    (A.card:ℝ) < (N:ℝ) ^ (1 - 1/(10:ℝ)^120)

private theorem clash (f g : ℕ → ℝ) (h : ∀ᶠ n in atTop, f n < g n)
    (h' : ∀ᶠ n in atTop, g n ≤ f n) : False := by
  obtain ⟨_, h₁, h₂⟩ := (h.and h').exists
  exact (not_lt_of_ge h₂) h₁

set_option maxRecDepth 4096 in
theorem negative_answer (h : Target) : ¬ AlmostFull := by
  intro ha
  unfold AlmostFull at ha
  have hδ : 0 < δ := by unfold δ; positivity
  exact clash (fun n => (F n : ℝ)) (fun n => (n : ℝ) ^ (1 - δ)) h (ha δ hδ)

def Hit (A : Finset ℕ) : Prop :=
  ∃ x ∈ A, ∃ y ∈ A, ∃ u ∈ A, ∃ v ∈ A,
    x ≠ y ∧ x ≠ u ∧ x ≠ v ∧ y ≠ u ∧ y ≠ v ∧ u ≠ v ∧
    x ^ 2 + y ^ 2 = u ^ 2 + v ^ 2

def RootClaim : Prop :=
  ∀ᶠ N : ℕ in atTop, ∀ A ⊆ Icc 1 N,
    (N : ℝ) ^ (1 - δ) ≤ (A.card : ℝ) → Hit A

theorem of_roots (hr : RootClaim) : Target := by
  classical
  unfold Target
  filter_upwards [show ∀ᶠ N : ℕ in atTop, ∀ A ⊆ Icc 1 N,
      (N : ℝ) ^ (1 - δ) ≤ (A.card : ℝ) → Hit A from hr] with N hN
  let S := (squares N).powerset.filter Sidon
  have hne : S.Nonempty := ⟨∅, by simp [S, Sidon]⟩
  obtain ⟨B,hB,hmax⟩ := exists_mem_eq_sup S hne Finset.card
  change ((S.sup Finset.card : ℕ) : ℝ) < _
  rw [hmax]
  obtain ⟨hsub, hsid⟩ := mem_filter.mp hB
  let A := (Icc 1 N).filter (fun n => n ^ 2 ∈ B)
  have hcov : B ⊆ A.image (fun n => n ^ 2) := by
    intro m hm
    obtain ⟨n, hn, rfl⟩ := mem_image.mp (mem_powerset.mp hsub hm)
    exact mem_image.mpr ⟨n, mem_filter.mpr ⟨hn,hm⟩,rfl⟩
  by_contra! h
  have hcard : B.card ≤ A.card := (card_le_card hcov).trans card_image_le
  obtain ⟨x,hx,y,hy,u,hu,v,hv,_,hxu,hxv,_,_,_,he⟩ :=
    hN A (filter_subset _ _) (h.trans (by exact_mod_cast hcard))
  have hb : ∀ z ∈ A, z ^ 2 ∈ B := fun _ hz => (mem_filter.mp hz).2
  rcases hsid _ (hb x hx) _ (hb y hy) _ (hb u hu) _ (hb v hv) he with h' | h'
  · exact hxu (Nat.pow_left_injective (by decide : (2:ℕ) ≠ 0) h'.1)
  · exact hxv (Nat.pow_left_injective (by decide : (2:ℕ) ≠ 0) h'.1)

theorem rotation (k j h b : ℤ) :
    (k*h + j*b)^2 + (k*b - j*h)^2 =
    (k*h - j*b)^2 + (k*b + j*h)^2 := by ring

open scoped RealInnerProductSpace
abbrev Vec (N : ℕ) := EuclideanSpace ℝ (Fin N)


variable {N : ℕ}

/-- The free constant phase includes both signs in one real family. -/
def wave (N : ℕ) (a b c : ℝ) : Vec N :=
  WithLp.toLp 2 fun i => Real.cos (a * ((i.val : ℝ)+1)^2 + b * ((i.val : ℝ)+1) + c)

def budget (N : ℕ) (M : ℝ) : Set (Vec N) :=
  closedConvexHull ℝ ({0} ∪ {u | ∃ a b c : ℝ, u = M • wave N a b c})

def Small (f : Vec N) : Prop := ‖f‖ ^ 2 ≤ (N : ℝ)

def Residual (f : Vec N) (M : ℝ) : Prop :=
  Small f ∧ ∀ a b c : ℝ, M * ⟪f, wave N a b c⟫ ≤ (N : ℝ)

theorem approximate (f : Vec N) (hf : Small f) (M : ℝ) :
    ∃ g ∈ budget N M, Small g ∧ Residual (f-g) M := by
  have h0 : (0 : Vec N) ∈ budget N M :=
    subset_closedConvexHull (Or.inl rfl)
  have hc : Convex ℝ (budget N M) := convex_closedConvexHull
  have hcl : IsClosed (budget N M) := isClosed_closedConvexHull
  obtain ⟨g,hg,he⟩ := exists_norm_eq_iInf_of_complete_convex
      ⟨0,h0⟩ hcl.isComplete hc f
  have hp := (norm_eq_iInf_iff_real_inner_le_zero hc hg).mp he
  have hpos := hp _ h0
  rw [zero_sub, inner_neg_right] at hpos
  have hsum : ‖f-g‖^2 + ‖g‖^2 + 2 * ⟪f-g,g⟫ = ‖f‖^2 := by
    rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
      ← real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_right,
      inner_sub_right, inner_sub_left, real_inner_comm g f]
    ring
  unfold Small at hf
  refine ⟨g,hg,?_,?_,?_⟩
  · unfold Small
    linarith [sq_nonneg ‖f-g‖]
  · unfold Small
    linarith [sq_nonneg ‖g‖]
  · intro a b c
    have h := hp (M • wave N a b c)
      (subset_closedConvexHull (Or.inr ⟨a,b,c,rfl⟩))
    rw [inner_sub_right, real_inner_smul_right] at h
    linarith [sq_nonneg ‖f-g‖, sq_nonneg ‖g‖]

def indicator (N : ℕ) (A : Finset ℕ) : Vec N :=
  WithLp.toLp 2 fun i => if i.val+1 ∈ A then 1 else 0

theorem small_indicator (A : Finset ℕ) : Small (indicator N A) := by
  unfold Small
  rw [EuclideanSpace.norm_sq_eq]
  calc
    _ ≤ ∑ _i : Fin N, (1 : ℝ) := by
      refine sum_le_sum fun i _ => ?_
      simp only [indicator, PiLp.toLp_apply]
      split <;> simp
    _ = _ := by simp

#print axioms approximate
#print axioms small_indicator


/-- Integer labels. The same label gives all four coordinates. -/
structure Label where
  k : ℤ
  j : ℤ
  h : ℤ
  b : ℤ
  deriving DecidableEq

namespace Label
def x (s : Label) := s.k*s.h + s.j*s.b
def y (s : Label) := s.k*s.b - s.j*s.h
def u (s : Label) := s.k*s.h - s.j*s.b
def v (s : Label) := s.k*s.b + s.j*s.h

def Good (s : Label) : Prop :=
  s.x ≠ s.y ∧ s.x ≠ s.u ∧ s.x ≠ s.v ∧ s.y ≠ s.u ∧ s.y ≠ s.v ∧ s.u ≠ s.v

open Classical in
def bad (s : Label) : ℝ := if s.Good then 0 else 1
end Label

def value (f : Vec N) (n : ℤ) : ℝ :=
  if h : n > 0 ∧ n ≤ (N : ℤ) then f ⟨n.toNat-1, by omega⟩ else 0

theorem value_sub (f g : Vec N) (n : ℤ) :
    value (f-g) n = value f n - value g n := by
  unfold value
  split <;> simp

theorem indicator_value (A : Finset ℕ) (z : ℤ) :
    value (indicator N A) z = 0 ∨
    (value (indicator N A) z = 1 ∧ z.toNat ∈ A ∧ (z.toNat : ℤ) = z) := by
  unfold value
  split
  · simp only [indicator, PiLp.toLp_apply]
    split
    · right
      have h : z.toNat - 1 + 1 = z.toNat := by omega
      exact ⟨rfl, by rwa [← h], by omega⟩
    · exact Or.inl rfl
  · exact Or.inl rfl

def average (S : Finset Label) (f : Label → ℝ) : ℝ :=
  (∑ s ∈ S, f s) / S.card

def four (S : Finset Label) (a b c d : Vec N) : ℝ :=
  average S fun s => value a s.x * value b s.y * value c s.u * value d s.v

def two (S : Finset Label) (a b : Vec N) : ℝ :=
  average S fun s => value a s.x * value b s.y

theorem no_hit_bound (S : Finset Label) (A : Finset ℕ) (ha : ¬ Hit A) :
    four S (indicator N A) (indicator N A) (indicator N A) (indicator N A) ≤
    average S Label.bad := by
  classical
  refine div_le_div_of_nonneg_right (sum_le_sum ?_) (by positivity)
  intro s _
  have hb : 0 ≤ s.bad := by unfold Label.bad; split <;> norm_num
  change value (indicator N A) s.x * value (indicator N A) s.y *
    value (indicator N A) s.u * value (indicator N A) s.v ≤ s.bad
  rcases indicator_value (N:=N) A s.x with h|⟨hx,hxA,hxZ⟩
  · simpa [h] using hb
  rcases indicator_value (N:=N) A s.y with h|⟨hy,hyA,hyZ⟩
  · simpa [h] using hb
  rcases indicator_value (N:=N) A s.u with h|⟨hu,huA,huZ⟩
  · simpa [h] using hb
  rcases indicator_value (N:=N) A s.v with h|⟨hv,hvA,hvZ⟩
  · simpa [h] using hb
  by_cases hg : s.Good
  · exfalso
    apply ha
    refine ⟨_,hxA,_,hyA,_,huA,_,hvA,?_⟩
    have he : s.x ^ 2 + s.y ^ 2 = s.u ^ 2 + s.v ^ 2 := rotation _ _ _ _
    have he' : s.x.toNat ^ 2 + s.y.toNat ^ 2 = s.u.toNat ^ 2 + s.v.toNat ^ 2 := by
      zify
      rw [hxZ,hyZ,huZ,hvZ]
      exact he
    unfold Label.Good at hg
    exact ⟨by omega, by omega, by omega, by omega, by omega, by omega, he'⟩
  · simp [hx,hy,hu,hv,Label.bad,hg]

theorem telescoping (S : Finset Label) (f a b : Vec N) :
    four S f f f f = four S a b a b +
      four S (f-a) f f f + four S a f (f-a) f +
      four S a (f-b) a f + four S a b a (f-b) := by
  unfold four average
  simp only [← add_div, ← sum_add_distrib]
  congr 1
  refine sum_congr rfl fun s _ => ?_
  simp only [value_sub]
  ring

theorem telescoping_two (S : Finset Label) (f a b : Vec N) :
    two S f f = two S a b + two S (f-a) f + two S a (f-b) := by
  unfold two average
  simp only [← add_div, ← sum_add_distrib]
  congr 1
  refine sum_congr rfl fun s _ => ?_
  simp only [value_sub]
  ring

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
theorem margin {L : ℝ} (h : 2 ≤ L) :
    0 < ((L^3)⁻¹ - 2 * (L^100)⁻¹)^2 - 6 * (L^100)⁻¹ ∧
    0 < (L^3)⁻¹ - 2 * (L^100)⁻¹ := by
  have hp : 0 < L := by linarith
  have h24 : 24 < L^94 := by
    have h' := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2) h 94
    norm_num at h'
    linarith
  have h4 : 4 < L^97 := by
    have h' := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2) h 97
    norm_num at h'
    linarith
  have hl : 1/(2*L^3) < (L^3)⁻¹ - 2 * (L^100)⁻¹ := by
    field_simp
    linarith
  have hu : 6 * (L^100)⁻¹ < (1/(2*L^3))^2 := by
    field_simp
    linarith
  have h0 : 0 < 1/(2*L^3) := by positivity
  exact ⟨sub_pos.mpr (hu.trans (pow_lt_pow_left₀ hl h0.le (by decide))),h0.trans hl⟩

#print axioms no_hit_bound
#print axioms telescoping
#print axioms telescoping_two
#print axioms margin


def Bounded (f : Vec N) (M : ℝ) := ∀ i, |f i| ≤ M

theorem bounded_indicator (A : Finset ℕ) : Bounded (indicator N A) 1 := by
  intro i
  simp only [indicator, PiLp.toLp_apply]
  split <;> simp

theorem bounded_budget {M : ℝ} (hM : 0 ≤ M) {f : Vec N} (hf : f ∈ budget N M) :
    Bounded f M := by
  intro i
  let B : Set (Vec N) := {v | |v i| ≤ M}
  have hc : Convex ℝ B := by
    intro x hx y hy a b ha hb he
    change |x i| ≤ M at hx
    change |y i| ≤ M at hy
    change |a*x i+b*y i| ≤ M
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
    calc
      _ ≤ a * M + b * M := add_le_add (mul_le_mul_of_nonneg_left hx ha)
        (mul_le_mul_of_nonneg_left hy hb)
      _ = M := by rw [← add_mul, he, one_mul]
  have hcl : IsClosed B := by
    change IsClosed {v : Vec N | |v i| ≤ M}
    exact isClosed_le (by fun_prop) continuous_const
  refine closedConvexHull_min ?_ hc hcl hf
  intro x hx
  rcases hx with hx | ⟨a,b,c,rfl⟩
  · rw [Set.mem_singleton_iff.mp hx]
    change |(0:ℝ)| ≤ M
    simpa using hM
  · change |M * Real.cos _| ≤ M
    rw [abs_mul, abs_of_nonneg hM]
    exact mul_le_of_le_one_right hM (Real.abs_cos_le_one _)

/-- These are open analytic obligations. A sample is specified before the set A.
    The inequalities apply uniformly to the indicated weights. -/
structure WeightEstimates (S : Finset Label) (N : ℕ) (L M₁ M₂ E : ℝ) : Prop where
  first : ∀ A ⊆ Icc 1 N, (N : ℝ) ^ (1 - δ) ≤ (A.card : ℝ) →
    (L^3)⁻¹ ≤ two S (indicator N A) (indicator N A)
  mean₁ : ∀ h f : Vec N, Residual h M₁ → Small f → |two S h f| ≤ E
  mean₂ : ∀ f h : Vec N, Small f → Residual h M₂ → |two S f h| ≤ E
  inv₁ : ∀ h a b c : Vec N, Residual h M₁ → Small a → Bounded b 1 → Bounded c 1 →
    |four S h b a c| ≤ E ∧ |four S a b h c| ≤ E
  inv₂ : ∀ h a b c : Vec N, Residual h M₂ → Small a → Bounded b M₁ → Bounded c M₁ →
    |four S b h c a| ≤ E ∧ |four S b a c h| ≤ E
  projection : ∀ a ∈ budget N M₁, ∀ b ∈ budget N M₂,
    (two S a b)^2 - E ≤ four S a b a b
structure Estimates (S : Finset Label) (N : ℕ) (L M₁ M₂ E : ℝ) : Prop
    extends WeightEstimates S N L M₁ M₂ E where
  repeats : average S Label.bad ≤ E

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
private theorem positive_mass {L E t p q : ℝ} (h : 2 ≤ L) (he : E = (L^100)⁻¹)
    (ht : (L^3)⁻¹ - 2*E ≤ t) (hp : t^2-E ≤ p) (hq : p-4*E ≤ q) :
    E < q := by
  subst E
  have hm := margin h
  have hl := pow_le_pow_left₀ hm.2.le ht 2
  linarith [hm.1]

theorem extraction {S : Finset Label} {L M₁ M₂ E : ℝ}
    (hL : 2 ≤ L) (hM : 0 ≤ M₁) (he : E = (L^100)⁻¹)
    (H : Estimates S N L M₁ M₂ E)
    (A : Finset ℕ) (hA : A ⊆ Icc 1 N) (hd : (N : ℝ) ^ (1 - δ) ≤ (A.card : ℝ)) :
    Hit A := by
  let f := indicator N A
  have hf : Small f := small_indicator A
  have hbf : Bounded f 1 := bounded_indicator A
  obtain ⟨a,ha,hsa,hra⟩ := approximate f hf M₁
  obtain ⟨b,hb,hsb,hrb⟩ := approximate f hf M₂
  have hba := bounded_budget hM ha
  have hm : (L^3)⁻¹ - 2*E ≤ two S a b := by
    have h₀ : (L^3)⁻¹ ≤ two S f f := H.first A hA hd
    have h₁ := (abs_le.mp (H.mean₁ _ _ hra hf)).2
    have h₂ := (abs_le.mp (H.mean₂ _ _ hsa hrb)).2
    linarith only [h₀, h₁, h₂, telescoping_two S f a b]
  have hq : four S a b a b - 4*E ≤ four S f f f f := by
    have h₁ := (abs_le.mp (H.inv₁ _ _ _ _ hra hf hbf hbf).1).1
    have h₂ := (abs_le.mp (H.inv₁ _ _ _ _ hra hsa hbf hbf).2).1
    have h₃ := (abs_le.mp (H.inv₂ _ _ _ _ hrb hf hba hba).1).1
    have h₄ := (abs_le.mp (H.inv₂ _ _ _ _ hrb hsb hba hba).2).1
    linarith only [h₁,h₂,h₃,h₄,telescoping S f a b]
  have hpos := positive_mass hL he hm (H.projection _ ha _ hb) hq
  by_contra hn
  exact (not_lt_of_ge ((no_hit_bound (N:=N) S A hn).trans H.repeats)) hpos

def M₁ (N : ℕ) := (N : ℝ) ^ (1 / 10^66 : ℝ)
def M₂ (N : ℕ) := (N : ℝ) ^ (1 / 10^14 : ℝ)
def scale (N : ℕ) := (N : ℝ) ^ δ

def AnalyticGoal : Prop :=
  ∀ᶠ N : ℕ in atTop, ∃ S : Finset Label,
    Estimates S N (scale N) (M₁ N) (M₂ N) ((scale N)^100)⁻¹

set_option maxRecDepth 4096 in
theorem reduction (h : AnalyticGoal) : RootClaim := by
  have hδ : 0 < δ := by unfold δ; positivity
  have hs : Tendsto scale atTop atTop :=
    (tendsto_rpow_atTop hδ).comp tendsto_natCast_atTop_atTop
  unfold RootClaim
  unfold AnalyticGoal at h
  filter_upwards [h, hs.eventually (eventually_ge_atTop 2)] with N hN hL
  obtain ⟨S, H⟩ := hN
  exact extraction hL (by unfold M₁; positivity) rfl H

theorem conditional_power (h : AnalyticGoal) : Target := of_roots (reduction h)

theorem conditional_answer (h : AnalyticGoal) : ¬ AlmostFull :=
  negative_answer (conditional_power h)

#print axioms bounded_budget
#print axioms extraction
#print axioms reduction
#print axioms conditional_power
#print axioms conditional_answer
#check @conditional_power


/- The actual sample for the asymptotic argument. The omitted axes and
   diagonals contain no primitive slope once K exceeds √2. -/
abbrev Pair := ℤ × ℤ

def side (r : ℕ) := Icc (-(r:ℤ)) (r:ℤ)

theorem side_card (r : ℕ) : (side r).card = 2*r+1 := by
  rw [side, Int.card_Icc]
  omega

def box (r : ℕ) := (side r) ×ˢ (side r)

def lengthSq (z : Pair) : ℝ := (z.1:ℝ)^2 + (z.2:ℝ)^2

def regular (z : Pair) : Prop := z.2 ≠ 0 ∧ z.1 ≠ z.2 ∧ z.1 ≠ -z.2

def K (N : ℕ) := (N:ℝ) ^ (1/1000:ℝ)
def radius (N : ℕ) := (N:ℝ) ^ (999/1000:ℝ)

open Classical in
def slopes (N : ℕ) : Finset Pair :=
  (box (2*⌊K N⌋₊+2)).filter fun z => regular z ∧ Int.gcd z.1 z.2 = 1 ∧
    (K N)^2 ≤ lengthSq z ∧ lengthSq z < (2*K N)^2

open Classical in
def lifts (N : ℕ) : Finset Pair :=
  (box (2*⌊radius N⌋₊+2)).filter fun z => lengthSq z ≤ (2*radius N)^2

def label (z l : Pair) : Label := ⟨z.1,z.2,l.1,l.2⟩

def makeLabel : Pair × Pair ↪ Label :=
  ⟨fun p => label p.1 p.2, by
    rintro ⟨⟨k,j⟩,h,b⟩ ⟨⟨k',j'⟩,h',b'⟩
    simp [label]
    tauto⟩

def sample (N : ℕ) := ((slopes N) ×ˢ (lifts N)).map makeLabel

theorem inner_box (N : ℕ) : box ⌊radius N⌋₊ ⊆ lifts N := by
  intro z hz
  obtain ⟨hx,hy⟩ := mem_product.mp hz
  obtain ⟨hl,hr⟩ := mem_Icc.mp hx
  obtain ⟨hb,ht⟩ := mem_Icc.mp hy
  refine mem_filter.mpr ⟨mem_product.mpr ⟨mem_Icc.mpr ⟨by omega,by omega⟩,
    mem_Icc.mpr ⟨by omega,by omega⟩⟩, ?_⟩
  have hp : 0 ≤ radius N := by unfold radius; positivity
  have hd := Nat.floor_le hp
  have hx' : |(z.1:ℝ)| ≤ radius N :=
    le_trans (abs_le.mpr ⟨by exact_mod_cast hl, by exact_mod_cast hr⟩) hd
  have hy' : |(z.2:ℝ)| ≤ radius N :=
    le_trans (abs_le.mpr ⟨by exact_mod_cast hb, by exact_mod_cast ht⟩) hd
  have h₁ := pow_le_pow_left₀ (abs_nonneg _) hx' 2
  have h₂ := pow_le_pow_left₀ (abs_nonneg _) hy' 2
  rw [sq_abs] at h₁ h₂
  unfold lengthSq
  nlinarith [sq_nonneg (radius N)]

def onLine (a b : ℤ) (z : Pair) := a*z.1 = b*z.2

open Classical in
def lineSet (t : Finset Pair) (a b : ℤ) := t.filter (onLine a b)

theorem line_bound {t : Finset Pair} {r : ℕ} (hs : t ⊆ box r) (a b : ℤ)
    (hab : a ≠ 0 ∨ b ≠ 0) : (lineSet t a b).card ≤ (side r).card := by
  classical
  rcases hab with ha|hb
  · refine card_le_card_of_injOn Prod.snd ?_ ?_
    · intro x hx
      exact (mem_product.mp (hs (mem_filter.mp hx).1)).2
    · intro x hx y hy he
      have h₁ : a*x.1 = b*x.2 := (mem_filter.mp hx).2
      have h₂ : a*y.1 = b*y.2 := (mem_filter.mp hy).2
      exact Prod.ext (mul_left_cancel₀ ha (h₁.trans ((congrArg (b*·) he).trans h₂.symm))) he
  · refine card_le_card_of_injOn Prod.fst ?_ ?_
    · intro x hx
      exact (mem_product.mp (hs (mem_filter.mp hx).1)).1
    · intro x hx y hy he
      have h₁ : a*x.1 = b*x.2 := (mem_filter.mp hx).2
      have h₂ : a*y.1 = b*y.2 := (mem_filter.mp hy).2
      exact Prod.ext he (mul_left_cancel₀ hb (h₁.symm.trans ((congrArg (a*·) he).trans h₂)))

theorem five_lines {k j h b : ℤ} (hr : regular (k,j))
    (hf : ¬ (label (k,j) (h,b)).Good) :
    h = 0 ∨ b = 0 ∨ h = b ∨ (k+j)*h=(k-j)*b ∨ (k-j)*h=(k+j)*b := by
  simp only [regular] at hr
  simp only [Label.Good, label, Label.x, Label.y, Label.u, Label.v] at hf
  obtain ⟨hj,hk,_⟩ := hr
  by_contra! H
  obtain ⟨hh,hb,hne,hp,hm⟩ := H
  have hjb := mul_ne_zero hj hb
  have hjh := mul_ne_zero hj hh
  have hd := mul_ne_zero (sub_ne_zero.mpr hk) (sub_ne_zero.mpr hne)
  have ha : k+j ≠ 0 := by omega
  have hs := mul_ne_zero ha (sub_ne_zero.mpr hne)
  apply hf
  exact ⟨fun e => hp (by linarith),fun e => hjb (by linarith),
    fun e => hd (by linarith),fun e => hs (by linarith),
    fun e => hjh (by linarith),fun e => hm (by linarith)⟩

open Classical in
theorem bad_card {t : Finset Pair} {r : ℕ} (hs : t ⊆ box r) {z : Pair} (hr : regular z) :
    (t.filter fun l => ¬ (label z l).Good).card ≤ 5 * (side r).card := by
  obtain ⟨k,j⟩ := z
  let a := lineSet t 1 0
  let b := lineSet t 0 1
  let c := lineSet t 1 1
  let d := lineSet t (k+j) (k-j)
  let e := lineSet t (k-j) (k+j)
  have sub : (t.filter fun l => ¬ (label (k,j) l).Good) ⊆ a ∪ b ∪ c ∪ d ∪ e := by
    rintro ⟨x,y⟩ h
    obtain ⟨ht,hf⟩ := mem_filter.mp h
    have h' := five_lines hr hf
    simp only [a,b,c,d,e,lineSet,mem_union,mem_filter,onLine,ht,true_and,zero_mul,
      one_mul,eq_comm (a := (0:ℤ))]
    tauto
  have hk : k-j ≠ 0 := sub_ne_zero.mpr hr.2.1
  have ha : a.card ≤ (side r).card := line_bound hs _ _ (by norm_num)
  have hb : b.card ≤ (side r).card := line_bound hs _ _ (by norm_num)
  have hc : c.card ≤ (side r).card := line_bound hs _ _ (by norm_num)
  have hd : d.card ≤ (side r).card := line_bound hs _ _ (Or.inr hk)
  have he : e.card ≤ (side r).card := line_bound hs _ _ (Or.inl hk)
  refine (card_le_card sub).trans ?_
  have h₁ := card_union_le a b
  have h₂ := card_union_le (a ∪ b) c
  have h₃ := card_union_le (a ∪ b ∪ c) d
  have h₄ := card_union_le (a ∪ b ∪ c ∪ d) e
  omega

#print axioms bad_card


theorem bad_sum (N : ℕ) :
    (∑ p ∈ sample N, p.bad) ≤ (slopes N).card * (5:ℝ) *
      ((side (2*⌊radius N⌋₊+2)).card : ℝ) := by
  classical
  rw [sample, sum_map, sum_product, mul_assoc]
  refine (sum_le_sum (g := fun _ => (5:ℝ) * (side (2*⌊radius N⌋₊+2)).card) ?_).trans ?_
  · intro z hz
    have h := bad_card (t:=lifts N) (r:=2*⌊radius N⌋₊+2) (filter_subset _ _)
      (z:=z) (mem_filter.mp hz).2.1
    change (∑ l ∈ lifts N, (label z l).bad) ≤ _
    have he (l : Pair) : (label z l).bad = if ¬ (label z l).Good then 1 else 0 := by
      unfold Label.bad
      split <;> simp_all
    simp only [he, sum_boole]
    exact_mod_cast h
  · simp

def width (N : ℕ) : ℝ := 2 * (⌊radius N⌋₊:ℝ) + 1

theorem many_lifts (N : ℕ) : width N ^ 2 ≤ ((lifts N).card : ℝ) := by
  have h := card_le_card (inner_box N)
  rw [box, card_product, side_card, ← sq] at h
  unfold width
  exact_mod_cast h

theorem repeat_bound (N : ℕ) : average (sample N) Label.bad ≤ 25 / width N := by
  have hw : 0 < width N := by unfold width; positivity
  have hc : ((sample N).card : ℝ) = ((slopes N).card : ℝ) * (lifts N).card := by
    simp [sample]
  unfold average
  by_cases hn : (sample N).card = 0
  · rw [hn]
    simp only [Nat.cast_zero, div_zero]
    positivity
  have hd : 0 < ((sample N).card : ℝ) := by positivity
  apply (div_le_div_iff₀ hd hw).mpr
  rw [hc]
  have hs : (0:ℝ) ≤ (slopes N).card := by positivity
  have hu : (5:ℝ) * (side (2*⌊radius N⌋₊+2)).card ≤ 25 * width N := by
    rw [side_card]
    unfold width
    push_cast
    linarith [show (0:ℝ) ≤ ⌊radius N⌋₊ by positivity]
  calc
    _ ≤ ((slopes N).card * (5:ℝ) * (side (2*⌊radius N⌋₊+2)).card) * width N :=
      mul_le_mul_of_nonneg_right (bad_sum N) hw.le
    _ ≤ ((slopes N).card * (25 * width N)) * width N := by
      rw [mul_assoc (↑(slopes N).card : ℝ) 5]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hu hs) hw.le
    _ = 25 * ((slopes N).card * (width N)^2) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (many_lifts N) hs) (by norm_num)

set_option maxRecDepth 4096 in
theorem repeats_eventually :
    ∀ᶠ N : ℕ in atTop, average (sample N) Label.bad ≤ ((scale N)^100)⁻¹ := by
  let b : ℝ := 999/1000 - δ * (100:ℕ)
  have hb : 0 < b := by norm_num [b, δ]
  have ht : Tendsto (fun n : ℕ => (n:ℝ)^b) atTop atTop :=
    (tendsto_rpow_atTop hb).comp tendsto_natCast_atTop_atTop
  filter_upwards [ht.eventually (eventually_ge_atTop 25), eventually_ge_atTop 1]
    with n ht' hn
  have hp : 0 < (n:ℝ) := by exact_mod_cast hn
  have hw : 0 < width n := by unfold width; positivity
  have hL : 0 < (scale n)^100 := by unfold scale; positivity
  refine (repeat_bound n).trans ?_
  rw [← one_div]
  apply (div_le_div_iff₀ hw hL).mpr
  rw [one_mul]
  calc
    _ ≤ (n:ℝ)^b * (scale n)^100 := mul_le_mul_of_nonneg_right ht' hL.le
    _ = radius n := by
      rw [scale, ← Real.rpow_mul_natCast hp.le, ← Real.rpow_add hp]
      unfold radius b
      congr 1
      ring
    _ ≤ width n := by
      unfold width
      linarith [Nat.lt_floor_add_one (radius n), show (0:ℝ) ≤ ⌊radius n⌋₊ by positivity]

/-- This remaining obligation fixes the primitive slopes and disk lifts explicitly. -/
def WeightGoal : Prop :=
  ∀ᶠ N : ℕ in atTop,
    WeightEstimates (sample N) N (scale N) (M₁ N) (M₂ N) ((scale N)^100)⁻¹

theorem assemble (h : WeightGoal) : AnalyticGoal := by
  unfold WeightGoal at h
  unfold AnalyticGoal
  filter_upwards [h, repeats_eventually] with N hp hr
  exact ⟨sample N, hp, hr⟩

theorem power_from_weights (h : WeightGoal) : Target := conditional_power (assemble h)
#print axioms inner_box
#print axioms repeat_bound
#print axioms repeats_eventually
#print axioms power_from_weights
#check @power_from_weights


/- The transition from one mean-square weight to two. We use unnormalized
   sums of absolute values and squared magnitudes on the N roots. -/
inductive Slot | x | u | y | v

def ordered (S : Finset Label) (i : Slot) (h a b c : Vec N) : ℝ :=
  match i with
  | .x => four S h b a c
  | .u => four S a b h c
  | .y => four S b h c a
  | .v => four S b a c h

theorem value_smul (t : ℝ) (f : Vec N) (z : ℤ) :
    value (t • f) z = t * value f z := by
  unfold value
  split <;> simp

theorem ordered_scale (S : Finset Label) (i : Slot) (h a b c : Vec N) (s t : ℝ) :
    ordered S i h (s • a) (t • b) (t • c) = s * t^2 * ordered S i h a b c := by
  cases i <;> simp only [ordered, four, average, ← mul_div_assoc, mul_sum]
  all_goals
    congr 1
    apply sum_congr rfl
    intro p _
    simp only [value_smul]
    ring

theorem ordered_sub (S : Finset Label) (i : Slot) (h a b c d : Vec N) :
    ordered S i h (a-d) b c = ordered S i h a b c - ordered S i h d b c := by
  cases i <;> simp only [ordered, four, average, ← sub_div, ← sum_sub_distrib]
  all_goals
    congr 1
    apply sum_congr rfl
    intro p _
    simp only [value_sub]
    ring

def cut (T : ℝ) (a : Vec N) : Vec N :=
  WithLp.toLp 2 fun i => if |a i| ≤ T then a i else 0

def absSum (a : Vec N) := ∑ i, |a i|

theorem cut_bounded {T : ℝ} (ht : 0 ≤ T) (a : Vec N) : Bounded (cut T a) T := by
  intro i
  simp only [cut,PiLp.toLp_apply]
  split <;> simp_all

theorem cut_tail (T : ℝ) {a : Vec N} (ha : Small a) :
    T * absSum (a - cut T a) ≤ (N : ℝ) := by
  unfold Small at ha
  rw [EuclideanSpace.norm_sq_eq] at ha
  unfold absSum
  rw [mul_sum]
  refine le_trans (sum_le_sum ?_) ha
  intro i _
  simp only [PiLp.sub_apply, cut, Real.norm_eq_abs]
  split
  · simp [sq_nonneg]
  · rename_i h
    rw [sub_zero, sq]
    exact mul_le_mul_of_nonneg_right (le_of_not_ge h) (abs_nonneg _)

theorem normalize {t : ℝ} (ht : 0 < t) {f : Vec N} (h : Bounded f t) :
    Bounded (t⁻¹ • f) 1 := by
  intro i
  change |t⁻¹ * f i| ≤ 1
  rw [abs_mul,abs_of_pos (inv_pos.mpr ht),inv_mul_le_iff₀ ht,mul_one]
  exact h i

def OneInput (S : Finset Label) (N : ℕ) (M X : ℝ) : Prop :=
  ∀ (i : Slot) (h a b c : Vec N), Residual h M → Bounded a 1 → Bounded b 1 →
    Bounded c 1 → |ordered S i h a b c| ≤ X

/-- Integrated form of (5) in the second (opposite) coordinate. -/
def Fibers (S : Finset Label) (N : ℕ) (Y : ℝ) : Prop :=
  ∀ (i : Slot) (h a b c : Vec N), Small h → Bounded b 1 → Bounded c 1 →
    |ordered S i h a b c| ≤ Y * (absSum a / N)

theorem two_inputs {S : Finset Label} (hn : 0 < (N : ℝ)) {M X Y T B : ℝ}
    (hy : 0 ≤ Y) (ht : 0 < T) (hb : 0 < B)
    (H : OneInput S N M X) (G : Fibers S N Y) (i : Slot) (h a b c : Vec N)
    (hr : Residual h M) (ha : Small a) (h₁ : Bounded b B) (h₂ : Bounded c B) :
    |ordered S i h a b c| ≤ B^2 * (T * X + Y * T⁻¹) := by
  let b' := B⁻¹ • b
  let c' := B⁻¹ • c
  let d := cut T a
  have hb' : Bounded b' 1 := normalize hb h₁
  have hc' : Bounded c' 1 := normalize hb h₂
  have hd : Bounded d T := cut_bounded ht.le a
  have hcut := H i h (T⁻¹ • d) b' c' hr (normalize ht hd) hb' hc'
  have hx : |ordered S i h d b' c'| ≤ T * X := by
    have e := ordered_scale S i h d b' c' T⁻¹ 1
    simp only [one_smul,one_pow,mul_one] at e
    rw [e, abs_mul, abs_of_pos (inv_pos.mpr ht), inv_mul_le_iff₀ ht] at hcut
    exact hcut
  have ht' : absSum (a-d) / N ≤ T⁻¹ := by
    rw [← one_div, div_le_div_iff₀ hn ht,one_mul,mul_comm]
    exact cut_tail T ha
  have htail := (G i h (a-d) b' c' hr.1 hb' hc').trans
    (mul_le_mul_of_nonneg_left ht' hy)
  rw [ordered_sub] at htail
  have hall : |ordered S i h a b' c'| ≤ T*X+Y*T⁻¹ := by
    have hsub := abs_add_le (ordered S i h d b' c')
      (ordered S i h a b' c' - ordered S i h d b' c')
    rw [add_sub_cancel] at hsub
    exact hsub.trans (add_le_add hx htail)
  have e := ordered_scale S i h a b c 1 B⁻¹
  simp only [one_smul,one_mul,inv_pow] at e
  unfold b' c' at hall
  rw [e, abs_mul, abs_of_pos (by positivity : 0 < (B^2)⁻¹),
    inv_mul_le_iff₀ (by positivity : 0 < B^2)] at hall
  exact hall

#print axioms two_inputs


/- Fixed positive powers throughout. The estimates are stated for real data.
   Taking the phase offset that aligns a complex correlation yields the real test. -/
def InverseGoal : Prop :=
  ∀ b : ℝ, 0 < b → b ≤ 1/10^60 → ∀ᶠ n : ℕ in atTop,
    ∀ (i : Slot) (h a f g : Vec n), Small h → Bounded a 1 → Bounded f 1 → Bounded g 1 →
    (n:ℝ)^(-b) ≤ |ordered (sample n) i h a f g| →
    ∃ p q r : ℝ, (n:ℝ)*(n:ℝ)^(-(10^48*b)) ≤ ⟪h, wave n p q r⟫

def FiberGoal : Prop :=
  ∀ η : ℝ, 0 < η → ∀ᶠ n : ℕ in atTop, Fibers (sample n) n ((n:ℝ)^η)

def err (n : ℕ) := ((scale n)^100)⁻¹

theorem err_eq (n : ℕ) : err n = (n:ℝ)^(-(δ*100)) := by
  unfold err scale
  rw [Real.rpow_neg (by positivity)]
  simpa using congrArg (fun x : ℝ => x⁻¹)
    (Real.rpow_mul_natCast (by positivity : (0:ℝ) ≤ n) δ 100).symm

theorem absorb (c : ℝ) {x y : ℝ} (hlt : x < y) :
    ∀ᶠ n : ℕ in atTop, c * (n:ℝ)^x ≤ (n:ℝ)^y := by
  have ht : Tendsto (fun n : ℕ => (n:ℝ)^(y-x)) atTop atTop :=
    (tendsto_rpow_atTop (sub_pos.mpr hlt)).comp tendsto_natCast_atTop_atTop
  filter_upwards [ht.eventually (eventually_ge_atTop c),eventually_ge_atTop 1]
    with n hc hn
  have h : 0 < (n:ℝ) := by exact_mod_cast hn
  change c ≤ (n:ℝ) ^ (y-x) at hc
  rwa [Real.rpow_sub h, le_div_iff₀ (by positivity)] at hc

theorem one_of_inverse (H : InverseGoal) {b ε : ℝ} (hb : 0 < b)
    (hb' : b ≤ 1 / 10^60) (he : 10^48*b < ε) :
    ∀ᶠ n : ℕ in atTop, OneInput (sample n) n ((n:ℝ)^ε) ((n:ℝ)^(-b)) := by
  filter_upwards [H b hb hb', eventually_gt_atTop 1] with n hN hn
  have h1 : (1:ℝ) < n := by exact_mod_cast hn
  have hp : (0:ℝ) < n := by linarith
  intro i h a f g hr ha hf hg
  by_contra! hbad
  obtain ⟨p,q,r,ht⟩ := hN i h a f g hr.1 ha hf hg hbad.le
  have hs := (mul_le_mul_of_nonneg_left ht
    (by positivity : 0 ≤ (n:ℝ)^ε)).trans (hr.2 p q r)
  rw [mul_left_comm, ← Real.rpow_add hp] at hs
  have hm := Real.rpow_lt_rpow_of_exponent_lt h1
    (by linarith : (0:ℝ) < ε + -(10^48*b))
  rw [Real.rpow_zero] at hm
  exact (not_lt_of_ge hs) (by simpa using mul_lt_mul_of_pos_left hm hp)

theorem rescaled_error {n b e : ℝ} (hn : 1 ≤ n) (hb : 0 < b) :
    (n^e)^2 * (n^(b/2)*n^(-b) + n^(b/8)*(n^(b/2))⁻¹) ≤
    2*n^(2*e-3*b/8) := by
  have hn0 : 0 < n := by linarith
  rw [← Real.rpow_mul_natCast hn0.le, ← Real.rpow_neg hn0.le,
    ← Real.rpow_add hn0, ← Real.rpow_add hn0, mul_add, ← Real.rpow_add hn0,
    ← Real.rpow_add hn0, two_mul]
  apply add_le_add <;> apply Real.rpow_le_rpow_of_exponent_le hn <;> norm_num <;> linarith

def Mixed (n : ℕ) (M B : ℝ) : Prop :=
  ∀ (i : Slot) (h a f g : Vec n), Residual h M → Small a → Bounded f B → Bounded g B →
    |ordered (sample n) i h a f g| ≤ err n

set_option maxRecDepth 4096 in
theorem mixed_of_inverse (H : InverseGoal) (G : FiberGoal) {b ε e : ℝ}
    (hb : 0 < b) (hb' : b ≤ 1/10^60) (he : 10^48*b < ε)
    (hg : 2*e-3*b/8 < -(δ*100)) :
    ∀ᶠ n : ℕ in atTop, Mixed n ((n:ℝ)^ε) ((n:ℝ)^e) := by
  filter_upwards [one_of_inverse H hb hb' he, G (b/8) (by positivity), absorb 2 hg,
    eventually_ge_atTop 1] with n hi hf hu hn
  have hn1 : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have hnp : 0 < (n:ℝ) := by linarith
  intro i h a f g hr ha h₁ h₂
  rw [err_eq]
  exact (two_inputs (T:=(n:ℝ)^(b/2)) hnp (by positivity) (by positivity)
    (by positivity) hi hf i h a f g hr ha h₁ h₂).trans ((rescaled_error hn1 hb).trans hu)

set_option maxRecDepth 4096 in
theorem replacement_budget (H : InverseGoal) (G : FiberGoal) :
    ∀ᶠ n : ℕ in atTop, Mixed n (M₁ n) 1 ∧ Mixed n (M₂ n) (M₁ n) := by
  have h₁ := mixed_of_inverse H G (b:=1/10^116) (ε:=1/10^66) (e:=0)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num [δ])
  have h₂ := mixed_of_inverse H G (b:=1/10^64) (ε:=1/10^14) (e:=1/10^66)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num [δ])
  filter_upwards [h₁,h₂] with n ha hb
  rw [Real.rpow_zero] at ha
  exact ⟨ha,hb⟩

#print axioms replacement_budget


/-- Form of (3) with the constant 500 from log P absorbed into c. -/
def PrimeGoal : Prop :=
  ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ᶠ n : ℕ in atTop, ∀ A ⊆ Icc 1 n,
    c * ((A.card:ℝ)/n)^2 / Real.log n - C*(n:ℝ)^(-(1/500:ℝ)) ≤
      two (sample n) (indicator n A) (indicator n A)

/-- The quantitative first moment continuity from (6). -/
def ContinuityGoal : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
    ∀ h f : Vec n, Residual h ((n:ℝ)^ε) → Small f →
      |two (sample n) h f| ≤ (n:ℝ)^(-ε/3) ∧ |two (sample n) f h| ≤ (n:ℝ)^(-ε/3)

/-- Restriction of (2) to real tensor products of interval phase sums. -/
def ProjectionGoal : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop, ∀ X Y : ℝ, 1 ≤ X → 1 ≤ Y →
    ∀ a ∈ budget n X, ∀ b ∈ budget n Y,
      (two (sample n) a b)^2 - C*(n:ℝ)^(-(1/10^12:ℝ)) * (X*Y)^2 ≤
        four (sample n) a b a b

set_option maxRecDepth 4096 in
theorem log_saving {c : ℝ} (hc : 0 < c) :
    ∀ᶠ n : ℕ in atTop, 2*Real.log n ≤ c * (n:ℝ)^δ := by
  have hd : 0 < δ := by unfold δ; positivity
  have hp : 0 < δ/2 := by positivity
  filter_upwards [absorb (2/(δ/2)/c) (show δ/2 < δ by linarith)] with n h
  have ht := Real.log_le_rpow_div (Nat.cast_nonneg n) hp
  calc
    _ ≤ 2*((n:ℝ)^(δ/2)/(δ/2)) := by linarith
    _ = c*(2/(δ/2)/c*(n:ℝ)^(δ/2)) := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left h hc.le

set_option maxRecDepth 4096 in
theorem first_budget (P : PrimeGoal) :
    ∀ᶠ n : ℕ in atTop, ∀ A ⊆ Icc 1 n, (n:ℝ)^(1-δ) ≤ (A.card:ℝ) →
      ((scale n)^3)⁻¹ ≤ two (sample n) (indicator n A) (indicator n A) := by
  obtain ⟨c,C,hc,_,hp⟩ := P
  have he : -(1/500:ℝ) < -(δ*3) := by norm_num [δ]
  filter_upwards [hp, log_saving hc, absorb C he, eventually_gt_atTop 1] with n hm hl he' hn
  intro A ha hd
  have hn1 : (1:ℝ) < n := by exact_mod_cast hn
  have hn0 : (0:ℝ) < n := by linarith
  have hlog := Real.log_pos hn1
  have hL : 0 < scale n := by unfold scale; positivity
  have hd' : (scale n)⁻¹ ≤ (A.card:ℝ) / n := by
    rw [le_div_iff₀ hn0,mul_comm,← div_eq_mul_inv,scale]
    rwa [Real.rpow_sub hn0,Real.rpow_one] at hd
  have ht : C * (n:ℝ)^(-(1 / 500:ℝ)) ≤ ((scale n)^3)⁻¹ := by
    unfold scale
    rw [← Real.rpow_mul_natCast hn0.le,← Real.rpow_neg hn0.le]
    simpa using he'
  have hmain : 2 * ((scale n)^3)⁻¹ ≤ c * ((A.card:ℝ)/n)^2 / Real.log n := by
    apply (le_div_iff₀ hlog).mpr
    have hlow := pow_le_pow_left₀ (by positivity) hd' 2
    calc
      _ = (2 * Real.log n) * ((scale n)^3)⁻¹ := by ring
      _ ≤ (c * scale n) * ((scale n)^3)⁻¹ :=
        mul_le_mul_of_nonneg_right hl (by positivity)
      _ = c * ((scale n)⁻¹)^2 := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left hlow hc.le
  linarith only [ht,hmain,hm A ha]

set_option maxRecDepth 4096 in
theorem continuity_budget (H : ContinuityGoal) {ε : ℝ}
    (he : 0 < ε) (hg : -ε/3 < -(δ*100)) :
    ∀ᶠ n : ℕ in atTop, ∀ h f : Vec n, Residual h ((n:ℝ)^ε) → Small f →
      |two (sample n) h f| ≤ err n ∧ |two (sample n) f h| ≤ err n := by
  filter_upwards [H ε he, eventually_ge_atTop 1] with n hh hn
  intro h f hr hs
  have hle : (n:ℝ)^(-ε/3) ≤ err n := by
    rw [err_eq]
    exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn) hg.le
  exact ⟨(hh h f hr hs).1.trans hle, (hh h f hr hs).2.trans hle⟩

set_option maxRecDepth 4096 in
theorem projection_budget (H : ProjectionGoal) :
    ∀ᶠ n : ℕ in atTop, ∀ a ∈ budget n (M₁ n), ∀ b ∈ budget n (M₂ n),
      (two (sample n) a b)^2 - err n ≤ four (sample n) a b a b := by
  obtain ⟨C,_,hp⟩ := H
  have he : -(1/10^12:ℝ)+(1/10^66+1/10^14)*(2:ℕ) < -(δ*100) := by norm_num [δ]
  filter_upwards [hp, absorb C he, eventually_ge_atTop 1] with n hh hC hn
  have hn1 : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have hn0 : 0 < (n:ℝ) := by linarith
  intro a ha b hb
  have h1 : 1 ≤ M₁ n := Real.one_le_rpow hn1 (by norm_num)
  have h2 : 1 ≤ M₂ n := Real.one_le_rpow hn1 (by norm_num)
  refine le_trans (sub_le_sub_left ?_ _) (hh _ _ h1 h2 a ha b hb)
  rw [err_eq,M₁,M₂,← Real.rpow_add hn0,← Real.rpow_mul_natCast hn0.le,
    mul_assoc, ← Real.rpow_add hn0]
  exact hC

set_option maxRecDepth 4096 in
theorem weight_reduction (P : PrimeGoal) (C : ContinuityGoal) (G : FiberGoal)
    (I : InverseGoal) (B : ProjectionGoal) : WeightGoal := by
  have h₁ := continuity_budget C (ε:=1/10^66) (by norm_num) (by norm_num [δ])
  have h₂ := continuity_budget C (ε:=1/10^14) (by norm_num) (by norm_num [δ])
  unfold WeightGoal
  filter_upwards [first_budget P, h₁, h₂, replacement_budget I G, projection_budget B]
    with n hp hc hd hi hb
  refine ⟨hp, fun h f hr hs => (hc h f hr hs).1, fun f h hs hr => (hd h f hr hs).2,
    ?_, ?_, hb⟩
  · intro h a b c hr hs hf hg
    exact ⟨hi.1 .x h a b c hr hs hf hg, hi.1 .u h a b c hr hs hf hg⟩
  · intro h a b c hr hs hf hg
    exact ⟨hi.2 .y h a b c hr hs hf hg, hi.2 .v h a b c hr hs hf hg⟩

/-- Conditional theorem. All five named antecedents still require proofs. -/
theorem from_estimates (P : PrimeGoal) (C : ContinuityGoal) (G : FiberGoal)
    (I : InverseGoal) (B : ProjectionGoal) : Target :=
  power_from_weights (weight_reduction P C G I B)

#print axioms first_budget
#print axioms continuity_budget
#print axioms projection_budget
#print axioms weight_reduction
#print axioms from_estimates
#check @from_estimates


theorem answer_from_estimates (P : PrimeGoal) (C : ContinuityGoal) (G : FiberGoal)
    (I : InverseGoal) (B : ProjectionGoal) : ¬ AlmostFull :=
  negative_answer (from_estimates P C G I B)

#print axioms answer_from_estimates
#check @answer_from_estimates


/- Pairwise comparison and arbitrarily many phases (Appendix B).
   Convex combinations are taken only after choosing one Gram vector per atom. -/
theorem gram_hull {U : Type} [AddCommGroup U] [Module ℝ U]
    (D : U →ₗ[ℝ] U →ₗ[ℝ] ℝ) (A : Set U) {m : ℕ} (v : U → Vec m) (E : ℝ)
    (h : ∀ p ∈ A, ∀ q ∈ A, ⟪v p,v q⟫ - E ≤ D p q) {x : U}
    (hx : x ∈ convexHull ℝ A) : -E ≤ D x x := by
  obtain ⟨ι,inst,w,z,hw,h1,hz,hs⟩ := mem_convexHull_iff_exists_fintype.mp hx
  let u : Vec m := ∑ i, w i • v (z i)
  have layer (y : U) (hy : y ∈ A) : ⟪u,v y⟫ - E ≤ D x y := by
    have he := sum_le_sum (s := univ) fun i _ =>
      mul_le_mul_of_nonneg_left (h (z i) (hz i) y hy) (hw i)
    simp only [mul_sub, sum_sub_distrib, ← sum_mul, h1, one_mul] at he
    rw [← hs, map_sum, LinearMap.sum_apply]
    unfold u
    simpa only [sum_inner, real_inner_smul_left, map_smul, LinearMap.smul_apply,
      smul_eq_mul] using he
  have last : ⟪u,u⟫ - E ≤ D x x := by
    have he := sum_le_sum (s := univ) fun i _ =>
      mul_le_mul_of_nonneg_left (layer (z i) (hz i)) (hw i)
    simp only [mul_sub, sum_sub_distrib, ← sum_mul, h1, one_mul] at he
    rw [show D x x = D x (∑ i, w i • z i) from congrArg (D x) hs.symm, map_sum]
    change ⟪u,∑ i, w i • v (z i)⟫ - E ≤ _
    simpa only [inner_sum, real_inner_smul_right, map_smul, smul_eq_mul] using he
  rw [real_inner_self_eq_norm_sq] at last
  linarith [sq_nonneg ‖u‖]

abbrev Plane := (Label → ℝ) × (Label → ℝ)

theorem avg_add (S : Finset Label) (f g : Label → ℝ) :
    average S (fun p => f p + g p) = average S f + average S g := by
  simp only [average, sum_add_distrib, add_div]

theorem avg_mul (S : Finset Label) (a : ℝ) (f : Label → ℝ) :
    average S (fun p => a * f p) = a * average S f := by
  simp only [average, ← mul_sum, mul_div_assoc]

def covariance (S : Finset Label) : Plane →ₗ[ℝ] Plane →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ (fun p q : Plane =>
    average S (fun s => p.1 s*q.2 s) - average S p.1 * average S q.1)
  (by
    intro x y z
    change average S (fun s => (x.1 s+y.1 s)*z.2 s) -
      average S (fun s => x.1 s+y.1 s)*average S z.1 = _
    simp only [add_mul, avg_add]
    ring)
  (by
    intro a x z
    change average S (fun s => (a*x.1 s)*z.2 s) -
      average S (fun s => a*x.1 s)*average S z.1 = _
    simp only [mul_assoc, avg_mul, smul_eq_mul]
    ring)
  (by
    intro z x y
    change average S (fun s => z.1 s*(x.2 s+y.2 s)) -
      average S z.1*average S (fun s => x.1 s+y.1 s) = _
    simp only [mul_add,avg_add]
    ring)
  (by
    intro a z x
    change average S (fun s => z.1 s*(a*x.2 s)) -
      average S z.1*average S (fun s => a*x.1 s) = _
    have he (s : Label) : z.1 s*(a*x.2 s) = a*(z.1 s*x.2 s) := by ring
    simp only [he, avg_mul, smul_eq_mul]
    ring)

theorem value_add (f g : Vec N) (n : ℤ) :
    value (f+g) n = value f n + value g n := by
  unfold value
  split <;> simp

def tensorValues (N : ℕ) : Vec N →ₗ[ℝ] Vec N →ₗ[ℝ] Plane :=
  LinearMap.mk₂ ℝ (fun a b : Vec N =>
    ((fun s : Label => value a s.x * value b s.y),
     (fun s : Label => value a s.u * value b s.v)))
  (by intro a b c; ext s <;> simp [value_add,add_mul])
  (by intro t a b; ext s <;> simp [value_smul,mul_assoc])
  (by intro a b c; ext s <;> simp [value_add,mul_add])
  (by intro t a b; ext s <;> simp [value_smul]; all_goals ring)

def generators (N : ℕ) (M : ℝ) : Set (Vec N) :=
  {0} ∪ {u | ∃ a b c : ℝ, u = M • wave N a b c}

def tensors (N : ℕ) (X Y : ℝ) : Set Plane :=
  {z | ∃ a ∈ generators N X, ∃ b ∈ generators N Y, z = tensorValues N a b}

#print axioms gram_hull
#print axioms tensorValues
#print axioms covariance


theorem tensor_budget {X Y : ℝ} {a b : Vec N} (ha : a ∈ budget N X) (hb : b ∈ budget N Y) :
    tensorValues N a b ∈ closedConvexHull ℝ (tensors N X Y) := by
  let A := closedConvexHull ℝ (tensors N X Y)
  have hc : Convex ℝ A := convex_closedConvexHull
  have hd : IsClosed A := isClosed_closedConvexHull
  let L := (tensorValues N).flip b
  have hL : generators N X ⊆ L ⁻¹' A := by
    intro x hx
    have hx' : generators N Y ⊆ tensorValues N x ⁻¹' A := by
      intro y hy
      exact subset_closedConvexHull (s:=tensors N X Y) (𝕜:=ℝ) ⟨x,hx,y,hy,rfl⟩
    exact closedConvexHull_min hx' (hc.linear_preimage (tensorValues N x))
      (hd.preimage (tensorValues N x).continuous_of_finiteDimensional) hb
  exact closedConvexHull_min hL (hc.linear_preimage L)
    (hd.preimage L.continuous_of_finiteDimensional) ha

theorem covariance_continuous (S : Finset Label) :
    Continuous (fun x : Plane => covariance S x x) := by
  simp only [covariance, LinearMap.mk₂_apply, average]
  fun_prop

theorem diagonal {S : Finset Label} {X Y E : ℝ} {m : ℕ} (v : Plane → Vec m)
    (h : ∀ p ∈ tensors N X Y, ∀ q ∈ tensors N X Y,
      ⟪v p,v q⟫ - E ≤ covariance S p q)
    {a b : Vec N} (ha : a ∈ budget N X) (hb : b ∈ budget N Y) :
    (two S a b)^2 - E ≤ four S a b a b := by
  have hh : convexHull ℝ (tensors N X Y) ⊆ {x | -E ≤ covariance S x x} :=
    fun _ hx => gram_hull (covariance S) _ v E h hx
  have hc : IsClosed {x | -E ≤ covariance S x x} :=
    isClosed_le continuous_const (covariance_continuous S)
  have hz := tensor_budget ha hb
  rw [closedConvexHull_eq_closure_convexHull] at hz
  have hq := closure_minimal hh hc hz
  change -E ≤ covariance S (tensorValues N a b) (tensorValues N a b) at hq
  simp only [covariance, LinearMap.mk₂_apply, tensorValues, ← mul_assoc] at hq
  unfold two four
  linarith only [hq]

/-- Pairwise, centered version of (B2). The vector assignment precedes both atoms. -/
def GramGoal : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop, ∀ X Y : ℝ, 1 ≤ X → 1 ≤ Y →
    ∃ m : ℕ, ∃ v : Plane → Vec m,
    ∀ p ∈ tensors n X Y, ∀ q ∈ tensors n X Y,
      ⟪v p,v q⟫ - C*(n:ℝ)^(-(1/10^12:ℝ))*(X*Y)^2 ≤ covariance (sample n) p q

theorem projection_from_gram (G : GramGoal) : ProjectionGoal := by
  obtain ⟨C,hc,h⟩ := G
  refine ⟨C,hc,?_⟩
  filter_upwards [h] with n hn
  intro X Y hx hy a ha b hb
  obtain ⟨m,v,hv⟩ := hn X Y hx hy
  exact diagonal v hv ha hb

theorem from_pairwise (P : PrimeGoal) (C : ContinuityGoal) (G : FiberGoal)
    (I : InverseGoal) (B : GramGoal) : Target :=
  from_estimates P C G I (projection_from_gram B)

#print axioms tensor_budget
#print axioms diagonal
#print axioms projection_from_gram
#print axioms from_pairwise
#check @from_pairwise


/-- Centering the common model in the actual finite probability space. -/
def centered (S : Finset Label) (f : Label → ℝ) : Vec (Fintype.card S) :=
  WithLp.toLp 2 fun i => (f ((Fintype.equivFin S).symm i) - average S f) /
    Real.sqrt (S.card : ℝ)

theorem avg_center (S : Finset Label) (f g : Label → ℝ) :
    average S (fun s => (f s - average S f) * (g s - average S g)) =
      average S (fun s => f s*g s) - average S f * average S g := by
  by_cases hs : S.card = 0
  · simp [average,hs]
  have hp : (S.card:ℝ) ≠ 0 := by exact_mod_cast hs
  simp only [average, sub_mul, mul_sub, sum_sub_distrib, ← sum_mul, ← mul_sum,
    sum_const, nsmul_eq_mul]
  field_simp
  ring

theorem centered_inner (S : Finset Label) (f g : Label → ℝ) :
    ⟪centered S f,centered S g⟫ =
    average S (fun s => f s*g s) - average S f * average S g := by
  rw [← avg_center, PiLp.inner_apply]
  let h (s : Label) := (f s-average S f)*(g s-average S g)/(S.card:ℝ)
  trans ∑ i, h (((Fintype.equivFin S).symm i).val)
  · refine sum_congr rfl fun i _ => ?_
    simp only [centered,PiLp.toLp_apply,Real.inner_apply,div_mul_div_comm,h,
      ← sq,Real.sq_sqrt (Nat.cast_nonneg _)]
  · rw [Equiv.sum_comp (Fintype.equivFin S).symm (fun s : S => h s.val)]
    change ∑ s ∈ S.attach, h s.val = _
    rw [sum_attach]
    exact (sum_div _ _ _).symm

theorem product_error {x y a b L t : ℝ} (hx : |x| ≤ L) (hb : |b| ≤ L)
    (h₁ : |x-a| ≤ t*L) (h₂ : |y-b| ≤ t*L) (ht : 0 ≤ t) (hL : 0 ≤ L) :
    x*y-a*b ≤ 2*t*L^2 := by
  calc
    _ = x*(y-b)+(x-a)*b := by ring
    _ ≤ |x| * |y-b| + |x-a| * |b| := by
      rw [← abs_mul, ← abs_mul]
      exact add_le_add (le_abs_self _) (le_abs_self _)
    _ ≤ L*(t*L) + (t*L)*L :=
      add_le_add (mul_le_mul hx h₂ (abs_nonneg _) hL)
        (mul_le_mul h₁ hb (abs_nonneg _) (mul_nonneg ht hL))
    _ = _ := by ring

/-- Real tensor version of the uncentered model comparison. Each p includes
    the values at both Z and W. The same projected function is used in all pairs. -/
def ModelGoal : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop, ∀ X Y : ℝ, 1 ≤ X → 1 ≤ Y →
    ∃ M : Plane → Label → ℝ, ∀ p ∈ tensors n X Y,
      |average (sample n) p.1| ≤ X*Y ∧
      |average (sample n) (M p)| ≤ X*Y ∧
      |average (sample n) p.1 - average (sample n) (M p)| ≤
        C*(n:ℝ)^(-(1/10^12:ℝ))*(X*Y) ∧
      ∀ q ∈ tensors n X Y,
        |average (sample n) (fun s => p.1 s*q.2 s) -
          average (sample n) (fun s => M p s*M q s)| ≤
          C*(n:ℝ)^(-(1/10^12:ℝ))*(X*Y)^2

theorem gram_of_model (H : ModelGoal) : GramGoal := by
  obtain ⟨C,hC,h⟩ := H
  refine ⟨3*C, by positivity, ?_⟩
  filter_upwards [h] with n hn
  intro X Y hx hy
  obtain ⟨M,hm⟩ := hn X Y hx hy
  refine ⟨Fintype.card (sample n), fun p => centered (sample n) (M p), ?_⟩
  intro p hp q hq
  obtain ⟨h₁,_,h₃,h₄⟩ := hm p hp
  obtain ⟨_,h₂,h₅,_⟩ := hm q hq
  have hx0 : 0 < X := by linarith
  have hy0 : 0 < Y := by linarith
  have hprod := product_error h₁ h₂ h₃ h₅ (by positivity) (by positivity)
  have hpair := (abs_le.mp (h₄ q hq)).1
  rw [centered_inner]
  simp only [covariance,LinearMap.mk₂_apply]
  linarith only [hprod,hpair]

theorem from_model (P : PrimeGoal) (C : ContinuityGoal) (G : FiberGoal)
    (I : InverseGoal) (B : ModelGoal) : Target :=
  from_pairwise P C G I (gram_of_model B)

#print axioms centered_inner
#print axioms gram_of_model
#print axioms from_model
#check @from_model


/- Independent divisor route for opposite coordinates. -/
theorem divisor_growth {ε : ℝ} (he : 0 < ε) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ n : ℕ, 0 < n → (n.divisors.card:ℝ) ≤ C * (n:ℝ)^ε := by
  have ht := tendsto_rpow_atTop he
  obtain ⟨T,hT⟩ := eventually_atTop.1
    ((ht.comp tendsto_natCast_atTop_atTop).eventually (eventually_ge_atTop 2) :
      ∀ᶠ p : ℕ in atTop, 2 ≤ (p:ℝ)^ε)
  let B := (2:ℝ)^ε
  have hB : 1 < B := Real.one_lt_rpow (by norm_num) he
  let A := 1 + (B-1)⁻¹
  have ha : 1 ≤ A := le_add_of_nonneg_right (inv_nonneg.mpr (by linarith))
  have hap : 0 < A := by linarith
  have hAB : 1 ≤ A*(B-1) := by
    unfold A
    rw [add_mul,one_mul,inv_mul_cancel₀ (by linarith)]
    linarith
  refine ⟨A^T,one_le_pow₀ ha,?_⟩
  intro n hn
  let f (p : ℕ) := if p < T then A else 1
  let v (p : ℕ) := (p : ℝ)^(n.factorization p)
  have hfac (p : ℕ) (hp : p ∈ n.primeFactors) :
      (n.factorization p:ℝ)+1 ≤ f p * (v p)^ε := by
    have h2 : (2:ℝ) ≤ p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
    have hz : 0 ≤ (p:ℝ) := by positivity
    unfold f v
    rw [← Real.rpow_natCast_mul hz, mul_comm ((n.factorization p:ℕ):ℝ),
      Real.rpow_mul_natCast hz]
    have hp' : B ≤ (p:ℝ)^ε := Real.rpow_le_rpow (by norm_num) h2 he.le
    have hq := one_add_mul_sub_le_pow (show -1 ≤ (p:ℝ)^ε by linarith) (n.factorization p)
    have hk : 0 ≤ (n.factorization p:ℝ) := by positivity
    split
    · refine le_trans ?_ (mul_le_mul_of_nonneg_left hq hap.le)
      have h₁ := mul_le_mul_of_nonneg_left hp' hap.le
      have h₂ := mul_le_mul_of_nonneg_left (show 1 ≤ A*((p:ℝ)^ε-1) by linarith) hk
      linarith
    · rename_i h
      have h₁ : 2 ≤ (p:ℝ)^ε := hT p (le_of_not_gt h)
      rw [one_mul]
      nlinarith
  have hprod : (∏ p ∈ n.primeFactors, f p) ≤ A^T := by
    unfold f
    rw [← prod_filter, prod_const]
    apply pow_le_pow_right₀ ha
    have hh : n.primeFactors.filter (fun p => p < T) ⊆ range T :=
      fun _ h => mem_range.mpr (mem_filter.mp h).2
    simpa using card_le_card hh
  have hrad (t : Finset ℕ) : (∏ p ∈ t, (v p)^ε) = (∏ p ∈ t, v p)^ε := by
    induction t using Finset.induction_on with
    | empty => simp
    | @insert p t h ih =>
      have hv : 0 ≤ v p := by unfold v; positivity
      have hs : 0 ≤ ∏ x ∈ t, v x := prod_nonneg fun x _ => by unfold v; positivity
      rw [prod_insert h, prod_insert h, ih, Real.mul_rpow hv hs]
  have hvn : (∏ p ∈ n.primeFactors, v p) = (n:ℝ) := by
    unfold v
    exact_mod_cast (Nat.prod_primeFactors_pow_factorization hn.ne').symm
  rw [Nat.card_divisors hn.ne',Nat.cast_prod]
  simp only [Nat.cast_add,Nat.cast_one]
  refine le_trans (Finset.prod_le_prod₀ (fun i _ => by positivity) hfac) ?_
  rw [prod_mul_distrib,hrad,hvn]
  exact mul_le_mul_of_nonneg_right hprod (by positivity)

theorem totient_divisors (n : ℕ) (hn : 0 < n) : n ≤ n.divisors.card * n.totient := by
  calc
    n = ∑ d ∈ n.divisors, d.totient := (Nat.sum_totient n).symm
    _ ≤ ∑ _d ∈ n.divisors, n.totient := by
      apply sum_le_sum
      intro d hd
      exact Nat.le_of_dvd (Nat.totient_pos.mpr hn)
        (Nat.totient_dvd_of_dvd (Nat.dvd_of_mem_divisors hd))
    _ = _ := by simp

#print axioms divisor_growth
#print axioms totient_divisors


def Cap (n : ℕ) (U : ℝ) : Prop :=
  ∀ m : ℕ, 0 < m → m ≤ 2*n → (m.divisors.card:ℝ) ≤ U

theorem cap_eventually {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, Cap n ((n:ℝ)^ε) := by
  obtain ⟨C,hC,h⟩ := divisor_growth (show 0 < ε/2 by positivity)
  filter_upwards [absorb (C*(2:ℝ)^(ε/2)) (show ε/2 < ε by linarith)] with n hh
  intro m hm hmn
  refine (h m hm).trans ?_
  have hl : (m:ℝ) ≤ 2*n := by exact_mod_cast hmn
  calc
    _ ≤ C*((2*(n:ℝ))^(ε/2)) :=
      mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) hl (by positivity))
        (by linarith)
    _ ≤ _ := by rw [Real.mul_rpow (by norm_num) (by positivity),← mul_assoc]; exact hh

theorem scale_product (n : ℕ) (hn : 0 < n) : K n * radius n = (n:ℝ) := by
  unfold K radius
  rw [← Real.rpow_add (by positivity : 0 < (n:ℝ))]
  norm_num

theorem scale_le (n : ℕ) (hn : 0 < n) : K n ≤ (n:ℝ) := by
  have h1 : (1:ℝ) ≤ n := by exact_mod_cast hn
  have h := Real.rpow_le_rpow_of_exponent_le h1 (by norm_num : (1/1000:ℝ) ≤ 1)
  rwa [Real.rpow_one] at h

theorem slopes_lower (n : ℕ) (hn : 0 < n) (hk : 8 ≤ K n) {U : ℝ}
    (hu : 0 ≤ U) (hd : Cap n U) : K n^2 ≤ 4*U*((slopes n).card:ℝ) := by
  classical
  let k (i : ℕ) := ⌊K n⌋₊ + 1 + i
  let r := ⌊K n/4⌋₊+1
  let t (i : ℕ) := (range (k i)).filter (fun j => (k i).Coprime j)
  let a := (range r).sigma t
  let emb (z : Σ _ : ℕ, ℕ) : Pair := (k z.1,z.2)
  have h₀ : 0 ≤ K n := by linarith
  have hlo (i : ℕ) : K n < (k i:ℝ) := by
    unfold k
    push_cast
    linarith [Nat.lt_floor_add_one (K n), (Nat.cast_nonneg i : 0 ≤ (i:ℝ))]
  have hhi (i : ℕ) (hi : i ∈ range r) : (k i:ℝ) ≤ (11/8)*K n := by
    have hi' : i ≤ ⌊K n / 4⌋₊ := Nat.le_of_lt_succ (mem_range.mp hi)
    have h : (i:ℝ) ≤ K n/4 :=
      le_trans (Nat.cast_le.mpr hi') (Nat.floor_le (by positivity))
    unfold k
    push_cast
    linarith [Nat.floor_le h₀]
  have hmap : Set.MapsTo emb a (slopes n) := by
    rintro ⟨i,j⟩ hz
    obtain ⟨hi,hj⟩ := mem_sigma.mp hz
    obtain ⟨hj',hc⟩ := mem_filter.mp hj
    have hjk : j < k i := mem_range.mp hj'
    have h1 : 1 < k i := by
      have : (1:ℝ) < k i := by linarith [hlo i]
      exact_mod_cast this
    have hjn : j ≠ 0 := by
      intro he
      subst j
      simp [Nat.Coprime] at hc
      omega
    have hb : k i ≤ 2*⌊K n⌋₊+2 := by
      have h : (k i:ℝ) ≤ 2*↑⌊K n⌋₊+2 := by
        linarith [hhi i hi,Nat.lt_floor_add_one (K n)]
      exact_mod_cast h
    change ((k i:ℤ),(j:ℤ)) ∈ slopes n
    refine mem_filter.mpr ⟨mem_product.mpr ⟨mem_Icc.mpr ⟨by omega,by omega⟩,
      mem_Icc.mpr ⟨by omega,by omega⟩⟩, ?_, ?_, ?_, ?_⟩
    · simp only [regular]
      omega
    · rw [Int.gcd_natCast_natCast]
      exact hc
    · unfold lengthSq
      push_cast
      exact le_add_of_le_of_nonneg (pow_le_pow_left₀ h₀ (hlo i).le 2) (sq_nonneg _)
    · unfold lengthSq
      push_cast
      have hsq := pow_le_pow_left₀ (by positivity) (hhi i hi) 2
      have hle := pow_le_pow_left₀ (by positivity : 0 ≤ (j:ℝ))
        (Nat.cast_le.mpr hjk.le) 2
      have hp : 0 < K n := by linarith
      nlinarith [sq_pos_of_pos hp]
  have hinj : Set.InjOn emb a := by
    rintro ⟨i,j⟩ _ ⟨i',j'⟩ _ he
    simp [emb,k] at he
    obtain ⟨rfl,rfl⟩ := he
    rfl
  have hcount := card_le_card_of_injOn emb hmap hinj
  have hrow (i : ℕ) (hi : i ∈ range r) : K n ≤ U*((t i).card:ℝ) := by
    have hp : 0 < k i := by
      unfold k
      omega
    have hm : k i ≤ 2*n := by
      have : (k i:ℝ) ≤ 2*n := by linarith [hhi i hi,scale_le n hn]
      exact_mod_cast this
    have ht : (t i).card = (k i).totient := (Nat.totient_eq_card_coprime _).symm
    rw [ht]
    refine (hlo i).le.trans ?_
    have hv : (k i:ℝ) ≤ ((k i).divisors.card:ℝ) * (k i).totient := by
      exact_mod_cast totient_divisors (k i) hp
    exact hv.trans (mul_le_mul_of_nonneg_right (hd _ hp hm) (by positivity))
  have htotal : (r:ℝ)*K n ≤ U*((slopes n).card:ℝ) := by
    have hz := sum_le_sum hrow
    simp only [sum_const,card_range,nsmul_eq_mul,← mul_sum] at hz
    refine hz.trans (mul_le_mul_of_nonneg_left ?_ hu)
    rw [← Nat.cast_sum, ← card_sigma]
    exact_mod_cast hcount
  have hr : K n / 4 < (r:ℝ) := by
    unfold r
    push_cast
    exact Nat.lt_floor_add_one _
  nlinarith [mul_le_mul_of_nonneg_right hr.le h₀]

theorem sample_lower (n : ℕ) (hn : 0 < n) (hk : 8 ≤ K n) {U : ℝ}
    (hu : 0 ≤ U) (hd : Cap n U) : (n:ℝ)^2 ≤ 4*U*((sample n).card:ℝ) := by
  have hw : radius n ≤ width n := by
    unfold width
    linarith [Nat.lt_floor_add_one (radius n), show (0:ℝ) ≤ ⌊radius n⌋₊ by positivity]
  have hr := (pow_le_pow_left₀ (by unfold radius; positivity) hw 2).trans (many_lifts n)
  have h := mul_le_mul (slopes_lower n hn hk hu hd) hr (sq_nonneg _) (by positivity)
  rw [← mul_pow,scale_product n hn,mul_assoc (4*U), ← Nat.cast_mul] at h
  simpa only [sample,card_map,card_product] using h

#print axioms cap_eventually
#print axioms slopes_lower
#print axioms sample_lower


def signedFactors (m : ℤ) : Finset ℤ :=
  (m.natAbs.divisors.image (fun x : ℕ => (x : ℤ))) ∪
  (m.natAbs.divisors.image (fun x : ℕ => -(x : ℤ)))

theorem mem_signed {k m : ℤ} (hd : k ∣ m) (hm : m ≠ 0) : k ∈ signedFactors m := by
  obtain ⟨a,rfl⟩ := hd
  have h : k.natAbs ∈ (k*a).natAbs.divisors := by
    rw [Nat.mem_divisors]
    exact ⟨by rw [Int.natAbs_mul]; exact dvd_mul_right _ _,by omega⟩
  by_cases hk : 0 ≤ k
  · exact mem_union_left _ (mem_image.mpr ⟨_,h,by omega⟩)
  · exact mem_union_right _ (mem_image.mpr ⟨_,h,by omega⟩)

theorem signed_bound {n : ℕ} {U : ℝ} (hc : Cap n U) {m : ℤ} (hm : m ≠ 0)
    (hl : m.natAbs ≤ 2*n) : ((signedFactors m).card:ℝ) ≤ 2*U := by
  have he : (signedFactors m).card ≤ m.natAbs.divisors.card + m.natAbs.divisors.card :=
    (card_union_le _ _).trans (Nat.add_le_add card_image_le card_image_le)
  have h : ((signedFactors m).card:ℝ) ≤
      (m.natAbs.divisors.card:ℝ) + (m.natAbs.divisors.card:ℝ) := by exact_mod_cast he
  linarith [hc m.natAbs (by omega) hl]

def coords (i : Slot) (p : Label) : Pair :=
  match i with
  | .x => (p.x,p.u)
  | .u => (p.u,p.x)
  | .y => (p.y,p.v)
  | .v => (p.v,p.y)

theorem coord_factors (i : Slot) (p : Label) :
    p.k ∣ (coords i p).1 + (coords i p).2 ∧ p.j ∣ (coords i p).1 - (coords i p).2 := by
  cases i
  · exact ⟨⟨2*p.h, by simp only [coords,Label.x,Label.u]; ring⟩,
      ⟨2*p.b, by simp only [coords,Label.x,Label.u]; ring⟩⟩
  · exact ⟨⟨2*p.h, by simp only [coords,Label.x,Label.u]; ring⟩,
      ⟨-2*p.b, by simp only [coords,Label.x,Label.u]; ring⟩⟩
  · exact ⟨⟨2*p.b, by simp only [coords,Label.y,Label.v]; ring⟩,
      ⟨-2*p.h, by simp only [coords,Label.y,Label.v]; ring⟩⟩
  · exact ⟨⟨2*p.b, by simp only [coords,Label.y,Label.v]; ring⟩,
      ⟨2*p.h, by simp only [coords,Label.y,Label.v]; ring⟩⟩

theorem same_label {p q : Label} (i : Slot) (hk : p.k ≠ 0) (hj : p.j ≠ 0)
    (he : coords i p = coords i q) (hs : (p.k,p.j) = (q.k,q.j)) : p = q := by
  obtain ⟨k,j,h,b⟩ := p
  obtain ⟨k',j',h',b'⟩ := q
  simp only [Prod.mk.injEq] at hs
  obtain ⟨rfl,rfl⟩ := hs
  have ha : k*h = k*h' ∧ j*b = j*b' ∨ k*b = k*b' ∧ j*h = j*h' := by
    cases i <;> simp only [coords,Label.x,Label.y,Label.u,Label.v,Prod.mk.injEq] at he
    · left; constructor <;> linarith
    · left; constructor <;> linarith
    · right; constructor <;> linarith
    · right; constructor <;> linarith
  rcases ha with ⟨h₁,h₂⟩|⟨h₁,h₂⟩
  · rw [mul_left_cancel₀ hk h₁,mul_left_cancel₀ hj h₂]
  · rw [mul_left_cancel₀ hk h₁,mul_left_cancel₀ hj h₂]

theorem sample_j {p : Label} (hp : p ∈ sample N) :
    p.j ≠ 0 ∧ p.j ∈ side (2*⌊K N⌋₊+2) := by
  classical
  obtain ⟨⟨z,l⟩,h,rfl⟩ := mem_map.mp hp
  have hz : z ∈ slopes N := (mem_product.mp h).1
  exact ⟨(mem_filter.mp hz).2.1.1,(mem_product.mp (mem_filter.mp hz).1).2⟩

def multiplicity (n : ℕ) (i : Slot) (x y : ℤ) : ℝ :=
  ((sample n).filter fun p => coords i p = (x,y)).card

theorem multiplicity_bound {n : ℕ} (hk : 8 ≤ K n) {U : ℝ} (hc : Cap n U)
    (i : Slot) (x y : ℤ) (hx : 0 < x) (hx' : x ≤ (n:ℤ))
    (hy : 0 < y) (hy' : y ≤ (n:ℤ)) :
    multiplicity n i x y ≤ (2*U) * (if x=y then 5*K n else 2*U) := by
  let A := (sample n).filter fun p => coords i p = (x,y)
  let J := if x=y then side (2*⌊K n⌋₊+2) else signedFactors (x-y)
  have hxy : x+y ≠ 0 := by omega
  let B : Finset Pair := (signedFactors (x+y)) ×ˢ J
  have hmap : Set.MapsTo (fun p : Label => (p.k,p.j)) A B := by
    intro p hp
    obtain ⟨hs,he⟩ := mem_filter.mp hp
    have hd := coord_factors i p
    rw [he] at hd
    change (p.k,p.j) ∈ ((signedFactors (x+y)) ×ˢ J : Finset Pair)
    refine mem_product.mpr ⟨mem_signed hd.1 hxy,?_⟩
    unfold J
    split
    · exact (sample_j hs).2
    · exact mem_signed hd.2 (by omega)
  have hi : Set.InjOn (fun p : Label => (p.k,p.j)) A := by
    intro p hp q hq hs
    obtain ⟨h₁,h₂⟩ := mem_filter.mp hp
    have hd := (coord_factors i p).1
    rw [h₂] at hd
    have hk' : p.k ≠ 0 := by
      intro he
      rw [he] at hd
      exact hxy (zero_dvd_iff.mp hd)
    exact same_label i hk' (sample_j h₁).1 (h₂.trans (mem_filter.mp hq).2.symm) hs
  have hb := card_le_card_of_injOn _ hmap hi
  unfold B at hb
  rw [card_product] at hb
  have hreal : multiplicity n i x y ≤ ((signedFactors (x+y)).card:ℝ)*J.card := by
    unfold multiplicity
    exact_mod_cast hb
  refine hreal.trans (mul_le_mul (signed_bound hc hxy (by omega)) ?_ (Nat.cast_nonneg J.card)
    ((Nat.cast_nonneg _).trans (signed_bound hc hxy (by omega))))
  unfold J
  split
  · rw [side_card]
    push_cast
    linarith [Nat.floor_le (by linarith : 0 ≤ K n)]
  · exact signed_bound hc (by omega) (by omega)

#print axioms multiplicity_bound


def root (i : Fin N) : ℤ := (i.val:ℤ)+1

theorem value_sum (a : Vec N) (x : ℤ) :
    |value a x| = ∑ j : Fin N, if x = root j then |a j| else 0 := by
  unfold value
  split
  · rename_i h
    let j : Fin N := ⟨x.toNat-1, by omega⟩
    rw [sum_eq_single j]
    · have he : x = root j := by unfold root j; simp; omega
      rw [ite_eq_left he]
    · intro l _ hne
      have : x ≠ root l := by
        intro he
        apply hne
        apply Fin.ext
        unfold root at he
        unfold j
        simp
        omega
      rw [ite_eq_right this]
    · simp
  · rename_i h
    rw [abs_zero]
    symm
    refine sum_eq_zero fun j _ => ite_eq_right ?_
    unfold root
    omega

theorem value_pair (a b : Vec N) (z : Pair) :
    |value a z.1| * |value b z.2| =
      ∑ j : Fin N, ∑ i : Fin N,
        if z = (root i,root j) then |a i| * |b j| else 0 := by
  rw [value_sum,value_sum,mul_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [sum_mul]
  refine sum_congr rfl fun i _ => ?_
  obtain ⟨x,y⟩ := z
  simp only [Prod.mk.injEq]
  split_ifs <;> simp_all

theorem grouped (n : ℕ) (i : Slot) (h a : Vec n) :
    (∑ p ∈ sample n, |value h (coords i p).1| * |value a (coords i p).2|) =
    ∑ l : Fin n, (∑ j : Fin n, multiplicity n i (root j) (root l) * |h j|) * |a l| := by
  simp_rw [value_pair]
  rw [sum_comm]
  refine sum_congr rfl fun l _ => ?_
  rw [sum_comm, sum_mul]
  refine sum_congr rfl fun j _ => ?_
  rw [← sum_filter,sum_const,nsmul_eq_mul,mul_assoc]
  rfl

theorem absSum_le {h : Vec N} (hs : Small h) : absSum h ≤ (N : ℝ) := by
  unfold Small at hs
  rw [EuclideanSpace.norm_sq_eq] at hs
  simp only [Real.norm_eq_abs] at hs
  have hcs := sum_mul_sq_le_sq_mul_sq univ (fun j => |h j|) (fun _ => (1:ℝ))
  simp only [mul_one,one_pow,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at hcs
  unfold absSum
  nlinarith [mul_le_mul_of_nonneg_right hs (Nat.cast_nonneg N : (0:ℝ) ≤ N)]

theorem abs_point {n : ℕ} (hn : 0 < n) {h : Vec n} (hs : Small h) (i : Fin n) :
    K n * |h i| ≤ (n:ℝ) := by
  have hk : (K n)^2 ≤ (n:ℝ) := by
    have hh := Real.rpow_le_rpow_of_exponent_le (show (1:ℝ) ≤ n by exact_mod_cast hn)
      (show (1/1000:ℝ)*(2:ℕ) ≤ 1 by norm_num)
    rw [Real.rpow_mul_natCast (by positivity),Real.rpow_one] at hh
    exact hh
  unfold Small at hs
  rw [EuclideanSpace.norm_sq_eq] at hs
  simp only [Real.norm_eq_abs] at hs
  have hh : |h i|^2 ≤ (n:ℝ) := le_trans
    (single_le_sum (f:=fun i => |h i|^2) (fun _ _ => sq_nonneg _) (mem_univ i)) hs
  nlinarith [sq_nonneg (K n - |h i|)]

theorem one_fiber (n : ℕ) (hn : 0 < n) (hk : 8 ≤ K n) {U : ℝ} (hu : 1 ≤ U)
    (hc : Cap n U) (i : Slot) (h : Vec n) (hs : Small h) (l : Fin n) :
    (∑ j : Fin n, multiplicity n i (root j) (root l) * |h j|) ≤ 14 * U^2 * n := by
  have hu0 : 0 ≤ U := by linarith
  have hb (j : Fin n) : multiplicity n i (root j) (root l) * |h j| ≤
      4 * U^2 * |h j| + if j=l then 10*U*n else 0 := by
    have hm := multiplicity_bound hk hc i (root j) (root l)
      (by unfold root; omega) (by unfold root; omega)
      (by unfold root; omega) (by unfold root; omega)
    by_cases he : j = l
    · subst j
      rw [ite_eq_left rfl] at hm
      rw [ite_eq_left rfl]
      have hl := mul_le_mul_of_nonneg_left (abs_point hn hs l) (by positivity : 0 ≤ 10 * U)
      have hh := mul_le_mul_of_nonneg_right hm (abs_nonneg (h l))
      linarith [show 0 ≤ 4 * U^2 * |h l| by positivity]
    · have he' : root j ≠ root l := by unfold root; omega
      rw [ite_eq_right he'] at hm
      rw [ite_eq_right he,add_zero]
      convert mul_le_mul_of_nonneg_right hm (abs_nonneg (h j)) using 1
      ring
  have hh := sum_le_sum (s:=univ) (fun j _ => hb j)
  rw [sum_add_distrib,← mul_sum] at hh
  simp only [sum_ite_eq',mem_univ,ite_true] at hh
  have hl := mul_le_mul_of_nonneg_left (absSum_le hs) (by positivity : 0 ≤ 4*U^2)
  unfold absSum at hl
  have hr := mul_le_mul_of_nonneg_right (show U ≤ U^2 by nlinarith) (Nat.cast_nonneg n : (0:ℝ) ≤ n)
  linarith only [hh,hl,hr]

#print axioms grouped
#print axioms one_fiber


def otherCoords (i : Slot) (p : Label) : Pair :=
  match i with
  | .x | .u => (p.y,p.v)
  | .y | .v => (p.x,p.u)

theorem ordered_eq (S : Finset Label) (i : Slot) (h a f g : Vec N) :
    ordered S i h a f g =
      average S (fun p => (value h (coords i p).1 * value a (coords i p).2) *
        (value f (otherCoords i p).1 * value g (otherCoords i p).2)) := by
  cases i <;> simp only [ordered, four, coords, otherCoords]
  all_goals
    congr 1
    funext p
    ring

theorem value_le {f : Vec N} (hf : Bounded f 1) (x : ℤ) : |value f x| ≤ 1 := by
  unfold value
  split
  · apply hf
  · norm_num

theorem weighted_fibers {n : ℕ} (hn : 0 < n) (hk : 8 ≤ K n) {U : ℝ}
    (hu : 1 ≤ U) (hc : Cap n U) : Fibers (sample n) n (56 * U^3) := by
  have hu0 : 0 < U := by linarith
  have hn0 : 0 < (n:ℝ) := by exact_mod_cast hn
  have hs := sample_lower n hn hk hu0.le hc
  have hcard : 0 < ((sample n).card:ℝ) := by
    by_contra! h
    have h0 := mul_nonpos_of_nonneg_of_nonpos (by positivity : 0 ≤ 4*U) h
    linarith [sq_pos_of_pos hn0]
  intro i h a f g hh hf hg
  rw [ordered_eq,average,abs_div,abs_of_pos hcard]
  apply (div_le_iff₀ hcard).mpr
  have hprod (p : Label) :
      |(value h (coords i p).1 * value a (coords i p).2) *
          (value f (otherCoords i p).1 * value g (otherCoords i p).2)| ≤
        |value h (coords i p).1| * |value a (coords i p).2| := by
    rw [abs_mul,abs_mul,abs_mul]
    exact mul_le_of_le_one_right (by positivity)
      ((mul_le_of_le_one_left (abs_nonneg _) (value_le hf _)).trans (value_le hg _))
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum (fun p _ => hprod p)).trans ?_)
  rw [grouped]
  refine (sum_le_sum (fun l _ => mul_le_mul_of_nonneg_right (one_fiber n hn hk hu hc i h hh l)
    (abs_nonneg (a l)))).trans ?_
  rw [← mul_sum]
  change 14 * U^2 * n * absSum a ≤ _
  have ha : 0 ≤ absSum a := sum_nonneg fun _ _ => abs_nonneg _
  calc
    _ = 14*U^2*(absSum a/(n:ℝ))*(n:ℝ)^2 := by field_simp
    _ ≤ 14*U^2*(absSum a/(n:ℝ))*(4*U*((sample n).card:ℝ)) :=
      mul_le_mul_of_nonneg_left hs (by positivity)
    _ = _ := by ring

theorem fibers_proved : FiberGoal := by
  intro η hη
  have ht : Tendsto K atTop atTop :=
    (tendsto_rpow_atTop (show (0:ℝ)<1/1000 by norm_num)).comp tendsto_natCast_atTop_atTop
  have he : η/4 * (3:ℕ) < η := by push_cast; linarith
  filter_upwards [ht.eventually (eventually_ge_atTop 8),
    cap_eventually (show 0 < η/4 by positivity), absorb 56 he, eventually_ge_atTop 1]
    with n hk hc h hn
  have hu := Real.one_le_rpow (show 1 ≤ (n:ℝ) by exact_mod_cast hn)
    (show 0 ≤ η/4 by positivity)
  rw [Real.rpow_mul_natCast (by positivity)] at h
  intro i f a b c hf hb hc'
  have ha : 0 ≤ absSum a := sum_nonneg fun _ _ => abs_nonneg _
  exact (weighted_fibers hn hk hu hc i f a b c hf hb hc').trans
    (mul_le_mul_of_nonneg_right h (by positivity))

#print axioms weighted_fibers
#print axioms fibers_proved
#check @fibers_proved

/- The exact lattice identity behind the first moment. -/
def modulus (z : Pair) : ℕ := (z.1^2 + z.2^2).toNat

theorem modulus_int (z : Pair) : (modulus z:ℤ) = z.1^2 + z.2^2 :=
  Int.toNat_of_nonneg (add_nonneg (sq_nonneg _) (sq_nonneg _))

theorem modulus_real (z : Pair) : (modulus z:ℝ) = lengthSq z := by
  unfold lengthSq
  exact_mod_cast modulus_int z

theorem slope_bounds {z : Pair} (hz : z ∈ slopes N) :
    0 < modulus z ∧ K N ^ 2 ≤ (modulus z:ℝ) ∧ (modulus z:ℝ) < 4*K N^2 := by
  classical
  obtain ⟨_,⟨hj,_,_⟩,_,hlo,hhi⟩ := mem_filter.mp hz
  refine ⟨?_, ?_⟩
  · have h : 0 < (modulus z : ℤ) := by
      rw [modulus_int]
      exact add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero hj)
    exact_mod_cast h
  · rw [modulus_real]
    exact ⟨hlo,by nlinarith⟩

theorem image_norm (z l : Pair) :
    ((label z l).x:ℝ)^2 + ((label z l).y:ℝ)^2 = lengthSq z * lengthSq l := by
  simp only [label, Label.x, Label.y, lengthSq]
  push_cast
  ring

theorem side_mem {r : ℝ} {a : ℤ} (h : (a:ℝ)^2 ≤ (2*r)^2) (hr : 0 ≤ r) :
    a ∈ side (2*⌊r⌋₊+2) := by
  have hp := Nat.lt_floor_add_one r
  have ha : |(a:ℝ)| ≤ 2*r := le_of_sq_le_sq (by rwa [sq_abs]) (by positivity)
  have hb : |(a:ℝ)| ≤ ((2*⌊r⌋₊+2:ℕ):ℝ) := by push_cast; linarith
  have hc : |a| ≤ ((2*⌊r⌋₊+2:ℕ):ℤ) := by exact_mod_cast hb
  exact mem_Icc.mpr (abs_le.mp hc)

theorem supported_lift {z l : Pair} (hn : 0 < N) (hz : z ∈ slopes N)
    {i j : Fin N} (hx : (label z l).x = root i) (hy : (label z l).y = root j) :
    l ∈ lifts N := by
  have hb (a : Fin N) : (root a:ℝ)^2 ≤ (N:ℝ)^2 := by
    have hh : (root a:ℝ) ≤ N := by exact_mod_cast (show root a ≤ (N:ℤ) by unfold root; omega)
    exact pow_le_pow_left₀ (by unfold root; push_cast; positivity) hh 2
  have ht := image_norm z l
  rw [hx,hy] at ht
  have hlo := (slope_bounds hz).2.1
  rw [modulus_real] at hlo
  have hp : 0 < K N := by unfold K; positivity
  have hl : 0 ≤ lengthSq l := by unfold lengthSq; positivity
  have hs : lengthSq l ≤ (2*radius N)^2 := by
    apply le_of_mul_le_mul_left _ (show 0 < K N^2 by positivity)
    have hmul : K N^2 * (2*radius N)^2 = 4*(N:ℝ)^2 := by
      rw [show K N^2 * (2*radius N)^2 = 4*(K N*radius N)^2 by ring, scale_product N hn]
    rw [hmul]
    nlinarith only [hb i,hb j,ht,mul_le_mul_of_nonneg_right hlo hl,sq_nonneg (N:ℝ)]
  refine mem_filter.mpr ⟨mem_product.mpr ⟨?_,?_⟩,hs⟩
  · exact side_mem ((le_add_of_nonneg_right (sq_nonneg _)).trans hs) (by unfold radius; positivity)
  · exact side_mem ((le_add_of_nonneg_left (sq_nonneg _)).trans hs) (by unfold radius; positivity)

theorem slope_units {z : Pair} (hz : z ∈ slopes N) :
    IsCoprime (modulus z:ℤ) z.1 ∧ IsCoprime (modulus z:ℤ) z.2 := by
  classical
  have hc := Int.isCoprime_iff_gcd_eq_one.mpr (mem_filter.mp hz).2.2.1
  rw [modulus_int]
  constructor
  · rw [add_comm, sq z.1]
    exact (hc.pow_right.add_mul_left_right z.1).symm
  · rw [sq z.2]
    exact (hc.symm.pow_right.add_mul_left_right z.2).symm

def relation (z : Pair) (x y : ℤ) : Prop := (modulus z:ℤ) ∣ z.1*x - z.2*y

instance (z : Pair) (x y : ℤ) : Decidable (relation z x y) := by
  unfold relation
  infer_instance

theorem lift_equations (z l : Pair) :
    z.1 * (label z l).x - z.2 * (label z l).y = (modulus z:ℤ)*l.1 ∧
    z.2 * (label z l).x + z.1 * (label z l).y = (modulus z:ℤ)*l.2 := by
  simp only [label,Label.x,Label.y,modulus_int]
  constructor <;> ring

theorem exact_lift {z : Pair} (hn : 0 < N) (hz : z ∈ slopes N) (i j : Fin N) :
    relation z (root i) (root j) ↔
    ∃! l : Pair, l ∈ lifts N ∧ (label z l).x = root i ∧ (label z l).y = root j := by
  have hp : (modulus z:ℤ) ≠ 0 := by exact_mod_cast (slope_bounds hz).1.ne'
  constructor
  · intro hc
    have hd : (modulus z:ℤ) ∣ z.2*root i + z.1*root j := by
      apply (slope_units hz).2.dvd_of_dvd_mul_left
      rw [show z.2*(z.2*root i + z.1*root j) =
          (modulus z:ℤ)*root i - z.1*(z.1*root i-z.2*root j) by rw [modulus_int]; ring]
      exact dvd_sub (dvd_mul_right _ _) (dvd_mul_of_dvd_right hc _)
    obtain ⟨h,hh⟩ := hc
    obtain ⟨b,hb⟩ := hd
    have hx : (label z (h,b)).x = root i := by
      apply mul_left_cancel₀ hp
      change (modulus z:ℤ)*(z.1*h+z.2*b) = _
      rw [mul_add,mul_left_comm _ z.1,mul_left_comm _ z.2,← hh,← hb,modulus_int]
      ring
    have hy : (label z (h,b)).y = root j := by
      apply mul_left_cancel₀ hp
      change (modulus z:ℤ)*(z.1*b-z.2*h) = _
      rw [mul_sub,mul_left_comm _ z.1,mul_left_comm _ z.2,← hh,← hb,modulus_int]
      ring
    refine ⟨(h,b),⟨supported_lift hn hz hx hy,hx,hy⟩,?_⟩
    rintro l ⟨_,hx',hy'⟩
    obtain ⟨ha,hc⟩ := lift_equations z l
    rw [hx',hy',hh] at ha
    rw [hx',hy',hb] at hc
    exact Prod.ext (mul_left_cancel₀ hp ha.symm) (mul_left_cancel₀ hp hc.symm)
  · rintro ⟨l,⟨_,hx,hy⟩,_⟩
    exact ⟨l.1, by rw [← hx,← hy]; exact (lift_equations z l).1⟩

#print axioms exact_lift

theorem value_signed (a : Vec N) (x : ℤ) :
    value a x = ∑ j : Fin N, if x = root j then a j else 0 := by
  unfold value
  split
  · rename_i h
    let j : Fin N := ⟨x.toNat-1, by omega⟩
    rw [sum_eq_single j]
    · have he : x = root j := by unfold root j; simp; omega
      rw [ite_eq_left he]
    · intro l _ hne
      refine ite_eq_right ?_
      intro he
      apply hne
      apply Fin.ext
      unfold root at he
      unfold j
      simp
      omega
    · simp
  · symm
    refine sum_eq_zero fun j _ => ite_eq_right ?_
    unfold root
    omega

def row (z : Pair) (a b : Vec N) : ℝ :=
  ∑ i : Fin N, ∑ j : Fin N, if relation z (root i) (root j) then a i * b j else 0

theorem row_eq {z : Pair} (hn : 0 < N) (hz : z ∈ slopes N) (a b : Vec N) :
    (∑ l ∈ lifts N, value a (label z l).x * value b (label z l).y) = row z a b := by
  have ex (l : Pair) : value a (label z l).x * value b (label z l).y =
      ∑ i : Fin N, ∑ j : Fin N,
        if (label z l).x = root i ∧ (label z l).y = root j then a i * b j else 0 := by
    rw [value_signed,value_signed,sum_mul]
    refine sum_congr rfl fun i _ => ?_
    rw [mul_sum]
    refine sum_congr rfl fun j _ => ?_
    split_ifs <;> simp_all
  simp_rw [ex]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  by_cases hc : relation z (root i) (root j)
  · obtain ⟨l,⟨hl,hxy⟩,hu⟩ := (exact_lift hn hz i j).mp hc
    rw [ite_eq_left hc, sum_eq_single_of_mem l hl, ite_eq_left hxy]
    exact fun l' hl' hne => ite_eq_right fun h => hne (hu l' ⟨hl',h⟩)
  · rw [ite_eq_right hc]
    apply sum_eq_zero
    intro l _
    refine ite_eq_right ?_
    rintro ⟨hx,hy⟩
    exact hc ⟨l.1, by rw [← hx,← hy]; exact (lift_equations z l).1⟩

theorem lattice_formula (hn : 0 < N) (a b : Vec N) :
    two (sample N) a b = (∑ z ∈ slopes N, row z a b) / (sample N).card := by
  unfold two average
  congr 1
  rw [sample,sum_map,sum_product]
  exact sum_congr rfl fun _ hz => row_eq hn hz a b

#print axioms lattice_formula

/- Counting primitive representations using the gcd of a determinant. -/
def det (a z : Pair) := a.1*z.2 - a.2*z.1
def dot (a z : Pair) := a.1*z.1 + a.2*z.2
def tag (m : ℕ) (w z : Pair) := Int.gcd m (det z w)

theorem circle_identity {m : ℕ} {a b : Pair} (ha : modulus a = m) (hb : modulus b = m) :
    det a b ^ 2 + dot a b ^ 2 = (m:ℤ)^2 := by
  calc
    _ = (a.1^2 + a.2^2)*(b.1^2 + b.2^2) := by unfold det dot; ring
    _ = _ := by rw [← modulus_int,← modulus_int,ha,hb,sq]

theorem cross_divides {m : ℕ} {w a b : Pair} (hw : modulus w = m) (hb : modulus b = m)
    (ht : tag m w a = tag m w b) :
    (m:ℤ) ∣ det a w * (b.1*w.2 + b.2*w.1) := by
  have hw' : w.1^2 + w.2^2 = (m:ℤ) := by rw [← modulus_int,hw]
  have hb' : b.1^2 + b.2^2 = (m:ℤ) := by rw [← modulus_int,hb]
  have hh : (m:ℤ) ∣ det b w * (b.1*w.2 + b.2*w.1) := by
    refine ⟨w.2^2-b.2^2,?_⟩
    unfold det
    linear_combination w.2^2 * hb' - b.2^2 * hw'
  have hg : (m:ℤ) ∣ (tag m w a:ℤ) * (b.1*w.2 + b.2*w.1) := by
    rw [ht,tag,Int.gcd_eq_gcd_ab,add_mul,mul_right_comm (det b w)]
    exact dvd_add (dvd_mul_of_dvd_left (dvd_mul_right _ _) _) (dvd_mul_of_dvd_left hh _)
  exact dvd_trans hg (mul_dvd_mul (Int.gcd_dvd_right ..) (dvd_refl _))

theorem same_tag {m : ℕ} {w a b : Pair} (hw : w ∈ slopes N) (hm : modulus w = m)
    (ha : modulus a = m) (hb : modulus b = m) (ht : tag m w a = tag m w b) :
    (m:ℤ) ∣ 2*det a b := by
  have hc := slope_units hw
  rw [hm] at hc
  apply (hc.1.mul_right hc.2).dvd_of_dvd_mul_left
  convert dvd_sub (cross_divides hm hb ht) (cross_divides hm ha ht.symm) using 1
  unfold det
  ring

def tagCode (m : ℕ) (w a : Pair) : ℤ × Bool :=
  (2*det a w / (m:ℤ),decide (0 ≤ dot a w))

theorem tag_card {m : ℕ} (hm : 0 < m) (s : Finset Pair)
    (hs : ∀ z ∈ s, modulus z = m)
    (hd : ∀ z ∈ s, ∀ w ∈ s, (m:ℤ) ∣ 2*det z w) : s.card ≤ 10 := by
  by_cases hne : s.Nonempty
  · obtain ⟨w,hw⟩ := hne
    have hp : 0 < (m:ℤ) := by exact_mod_cast hm
    have eqn (z : Pair) (hz : z ∈ s) : (tagCode m w z).1 * (m:ℤ) = 2*det z w :=
      Int.ediv_mul_cancel (hd _ hz _ hw)
    have hle : s.card ≤ ((side 2) ×ˢ (univ : Finset Bool)).card := by
      apply card_le_card_of_injOn (tagCode m w)
      · intro z hz
        apply mem_product.mpr
        refine ⟨mem_Icc.mpr ⟨?_,?_⟩,mem_univ _⟩
        · apply le_of_mul_le_mul_right _ hp
          rw [eqn z hz]
          have h := circle_identity (hs _ hz) (hs _ hw)
          norm_num
          nlinarith [sq_nonneg (dot z w)]
        · apply le_of_mul_le_mul_right _ hp
          rw [eqn z hz]
          have h := circle_identity (hs _ hz) (hs _ hw)
          norm_num
          nlinarith [sq_nonneg (dot z w)]
      · intro a ha b hb he
        have hd' : det a w = det b w := by
          have he' := eqn a ha
          rw [he,eqn b hb] at he'
          omega
        have hu := circle_identity (hs _ ha) (hs _ hw)
        rw [hd'] at hu
        have hv := circle_identity (hs _ hb) (hs _ hw)
        have hq : dot a w ^ 2 = dot b w ^ 2 := by linarith
        have ht : dot a w = dot b w := by
          rcases sq_eq_sq_iff_eq_or_eq_neg.mp hq with e | e
          · exact e
          · have hsign := congrArg Prod.snd he
            simp only [tagCode, decide_eq_decide] at hsign
            omega
        have hp' : w.1^2+w.2^2 ≠ 0 := by rw [← modulus_int,hs w hw]; exact hp.ne'
        unfold det at hd'
        unfold dot at ht
        apply Prod.ext
        · apply mul_left_cancel₀ hp'
          linear_combination w.2 * hd' + w.1 * ht
        · apply mul_left_cancel₀ hp'
          linear_combination -w.1 * hd' + w.2 * ht
    simpa [side_card] using hle
  · simp [not_nonempty_iff_eq_empty.mp hne]

theorem norm_card {m : ℕ} (hm : 0 < m) (n : ℕ) :
    ((slopes n).filter fun z => modulus z = m).card ≤ 10 * m.divisors.card := by
  let s := (slopes n).filter fun z => modulus z = m
  by_cases hne : s.Nonempty
  · obtain ⟨w,hw⟩ := hne
    obtain ⟨hw',hmw⟩ := mem_filter.mp hw
    have hmap : Set.MapsTo (tag m w) (s: Set Pair) (m.divisors : Set ℕ) := by
      intro z _
      exact Nat.mem_divisors.mpr ⟨Int.natCast_dvd_natCast.mp (Int.gcd_dvd_left ..),hm.ne'⟩
    change s.card ≤ _
    rw [card_eq_sum_card_fiberwise hmap]
    calc
      _ ≤ ∑ _ ∈ m.divisors, 10 := by
        refine sum_le_sum fun d _ => tag_card hm _ ?_ ?_
        · exact fun z hz => (mem_filter.mp (mem_filter.mp hz).1).2
        · intro a ha b hb
          obtain ⟨has,hta⟩ := mem_filter.mp ha
          obtain ⟨hbs,htb⟩ := mem_filter.mp hb
          exact same_tag hw' hmw (mem_filter.mp has).2 (mem_filter.mp hbs).2 (hta.trans htb.symm)
      _ = _ := by simp [mul_comm]
  · change s.card ≤ _
    simp [not_nonempty_iff_eq_empty.mp hne]

#print axioms norm_card

/- Fourier analysis on the actual sets of complex roots. -/
def grid (m : ℕ) : Finset ℂ := Polynomial.nthRootsFinset m 1

theorem grid_mem {m : ℕ} (hm : 0 < m) {z : ℂ} : z ∈ grid m ↔ z^m = 1 :=
  Polynomial.mem_nthRootsFinset hm 1

theorem grid_card {m : ℕ} (hm : 0 < m) : (grid m).card = m :=
  (Complex.isPrimitiveRoot_exp m hm.ne').card_nthRootsFinset

theorem grid_unit {m : ℕ} (hm : 0 < m) {z : ℂ} (hz : z ∈ grid m) : ‖z‖ = 1 := by
  apply (pow_left_inj₀ (norm_nonneg _) zero_le_one hm.ne').mp
  rw [← norm_pow,(grid_mem hm).mp hz,norm_one,one_pow]

theorem grid_ne {m : ℕ} (hm : 0 < m) {z : ℂ} (hz : z ∈ grid m) : z ≠ 0 :=
  norm_ne_zero_iff.mp (by rw [grid_unit hm hz]; exact one_ne_zero)

theorem sum_permute {α β : Type} [DecidableEq α] [AddCommMonoid β] (s : Finset α)
    (f : α → β) (e : α → α) (h : ∀ z ∈ s, e z ∈ s) (hi : Set.InjOn e ↑s) :
    ∑ z ∈ s, f (e z) = ∑ z ∈ s, f z := by
  have he : s.image e = s := eq_of_subset_of_card_le
      (image_subset_iff.mpr h) (card_image_iff.mpr hi).ge
  rw [← sum_image hi,he]

theorem grid_perm {m : ℕ} (hm : 0 < m) {k : ℤ} (hk : IsCoprime (m:ℤ) k)
    (f : ℂ → ℝ) : ∑ z ∈ grid m, f (z ^ k) = ∑ z ∈ grid m, f z := by
  obtain ⟨u,v,h⟩ := hk
  have inv (z : ℂ) (hz : z ∈ grid m) : (z ^ k)^v = z := by
    calc
      _ = (z ^ (m:ℤ))^u * (z ^ k)^v := by rw [zpow_natCast,(grid_mem hm).mp hz,one_zpow,one_mul]
      _ = z ^ (u*(m:ℤ)+v*k) := by rw [zpow_add₀ (grid_ne hm hz),mul_comm u,mul_comm v,zpow_mul,zpow_mul]
      _ = _ := by rw [h,zpow_one]
  refine sum_permute _ _ _ ?_ ?_
  · intro z hz
    apply (grid_mem hm).mpr
    rw [← zpow_natCast,← zpow_mul,mul_comm,zpow_mul,zpow_natCast,(grid_mem hm).mp hz,one_zpow]
  · intro a ha b hb he
    exact (inv a ha).symm.trans ((congrArg (fun z : ℂ => z^v) he).trans (inv b hb))

theorem grid_ortho {m : ℕ} (hm : 0 < m) (r : ℤ) :
    ∑ z ∈ grid m, z^r = if (m:ℤ) ∣ r then (m:ℂ) else 0 := by
  split
  · rename_i h
    obtain ⟨t,rfl⟩ := h
    calc
      _ = ∑ _z ∈ grid m, (1:ℂ) := by
        refine sum_congr rfl fun z hz => ?_
        rw [zpow_mul,zpow_natCast,(grid_mem hm).mp hz,one_zpow]
      _ = _ := by simp [grid_card hm]
  · rename_i h
    let ξ : ℂ := Complex.exp (2 * Real.pi * Complex.I / m)
    have hs : IsPrimitiveRoot ξ m := Complex.isPrimitiveRoot_exp _ hm.ne'
    have hx := grid_ne hm ((grid_mem hm).mpr hs.pow_eq_one)
    have he : ξ ^ r * (∑ z ∈ grid m, z ^ r) = ∑ z ∈ grid m, z ^ r := by
      rw [mul_sum]
      simp_rw [← mul_zpow]
      apply sum_permute (grid m) (fun z : ℂ => z^r) (fun z : ℂ => ξ*z)
      · intro z hz
        exact (grid_mem hm).mpr (by rw [mul_pow,hs.pow_eq_one,(grid_mem hm).mp hz,one_mul])
      · exact fun _ _ _ _ hh => mul_left_cancel₀ hx hh
    by_contra hne
    exact h ((hs.zpow_eq_one_iff_dvd r).mp (mul_right_cancel₀ hne (he.trans (one_mul _).symm)))

def ft (f : Vec N) (z : ℂ) := ∑ i : Fin N, (f i:ℂ)*z^(i.val+1)

theorem row_ft {z : Pair} (hz : z ∈ slopes N) (f g : Vec N) :
    (modulus z:ℂ) * (row z f g : ℂ) =
      ∑ w ∈ grid (modulus z), ft f (w^z.1) * ft g (w^(-z.2)) := by
  have hm := (slope_bounds hz).1
  unfold row ft
  push_cast
  simp_rw [sum_mul, mul_sum]
  rw [sum_comm (s := grid (modulus z))]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm (s := grid (modulus z))]
  refine sum_congr rfl fun j _ => ?_
  trans ((f i : ℂ)*(g j:ℂ)) * (∑ w ∈ grid (modulus z), w^(z.1*root i-z.2*root j))
  · rw [grid_ortho hm]
    by_cases hc : (modulus z:ℤ) ∣ z.1*root i-z.2*root j
    · have hc' : relation z (root i) (root j) := hc
      simp [hc,hc',mul_comm]
    · have hc' : ¬ relation z (root i) (root j) := hc
      simp [hc,hc']
  rw [mul_sum]
  refine sum_congr rfl fun w hw => ?_
  have ee (k : ℤ) (a : Fin N) : w^(k*root a) = (w^k)^(a.val+1) := by
    rw [zpow_mul,show root a = ((a.val+1:ℕ):ℤ) by simp [root],zpow_natCast]
  rw [sub_eq_add_neg,← neg_mul,zpow_add₀ (grid_ne hm hw),ee,ee]
  ring

#print axioms grid_ortho
#print axioms grid_perm
#print axioms row_ft

theorem ft_residual {M : ℝ} {f : Vec N} (hf : Residual f M) {z : ℂ}
    (hz : ‖z‖ = 1) : M * ‖ft f z‖ ≤ (N:ℝ) := by
  obtain ⟨θ,hθ⟩ := (Complex.norm_eq_one_iff z).mp hz
  let c := -(ft f z).arg
  have he : ft f z * Complex.exp ((c:ℂ) * Complex.I) = (‖ft f z‖:ℂ) := by
    calc
      _ = (‖ft f z‖:ℂ) * Complex.exp (((ft f z).arg:ℂ)*Complex.I) *
          Complex.exp ((c:ℂ) * Complex.I) := by rw [Complex.norm_mul_exp_arg_mul_I]
      _ = _ := by
        rw [mul_assoc,← Complex.exp_add]
        simp [c]
  have hw : ‖ft f z‖ = ⟪f,wave N 0 θ c⟫ := by
    rw [← Complex.ofReal_re ‖ft f z‖,← he, ft, sum_mul, Complex.re_sum, PiLp.inner_apply]
    apply sum_congr rfl
    intro i _
    rw [mul_assoc,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
    have hphase : z^(i.val+1) * Complex.exp ((c:ℂ) * Complex.I) =
        Complex.exp (((θ*((i.val:ℝ)+1) + c:ℝ):ℂ)*Complex.I) := by
      rw [← hθ,← Complex.exp_natCast_mul,← Complex.exp_add]
      push_cast
      congr 1
      ring
    rw [hphase,Complex.exp_ofReal_mul_I_re,Real.inner_apply]
    simp [wave,mul_comm]
  rw [hw]
  exact hf.2 0 θ c

open scoped ComplexConjugate

def col (n : ℕ) (z : ℂ) : EuclideanSpace ℂ (Fin n) :=
  WithLp.toLp 2 fun i => z^(i.val+1)

def cv (f : Vec N) : EuclideanSpace ℂ (Fin N) :=
  WithLp.toLp 2 fun i => (f i:ℂ)

theorem small_cv {f : Vec N} (hf : Small f) : ‖cv f‖^2 ≤ (N:ℝ) := by
  unfold Small at hf
  rw [EuclideanSpace.norm_sq_eq] at hf ⊢
  simpa [cv] using hf

theorem ft_inner (f : Vec N) (z : ℂ) : inner ℂ (cv f) (col N z) = ft f z := by
  simp [PiLp.inner_apply,RCLike.inner_apply,cv,col,ft,mul_comm]

theorem partial_period {z : ℂ} {m : ℕ} (hm : 0 < m) (hz : z^m = 1) (hne : z ≠ 1)
    (n : ℕ) : ‖∑ i : Fin n, z^(i.val+1)‖ ≤ (m:ℝ) := by
  have hu := grid_unit hm ((grid_mem hm).mpr hz)
  have he : (∑ i ∈ range n, z^i) = ∑ i ∈ range (n%m), z^i := by
    apply mul_right_cancel₀ (sub_ne_zero.mpr hne)
    rw [geom_sum_mul,geom_sum_mul]
    conv_lhs => rw [← Nat.mod_add_div n m, pow_add,pow_mul,hz,one_pow,mul_one]
  rw [Fin.sum_univ_eq_sum_range (fun i => z^(i+1))]
  simp_rw [pow_succ]
  rw [← sum_mul, norm_mul,hu,mul_one,he]
  apply (norm_sum_le _ _).trans
  simp only [norm_pow,hu,one_pow,sum_const,card_range,nsmul_eq_mul,mul_one]
  exact_mod_cast (Nat.mod_lt n hm).le

theorem col_dot {Q m r : ℕ} {z w : ℂ} (hm : 0 < m) (hr : 0 < r)
    (hmq : m ≤ Q) (hrq : r ≤ Q) (hz : z ∈ grid m) (hw : w ∈ grid r) (n : ℕ) :
    ‖inner ℂ (col n z) (col n w)‖ ≤ (if z = w then (n:ℝ) else 0) + (Q:ℝ)^2 := by
  have hu := grid_unit hm hz
  by_cases he : z = w
  · subst w
    rw [ite_eq_left rfl]
    apply le_add_of_le_of_nonneg _ (sq_nonneg _)
    rw [PiLp.inner_apply]
    apply (norm_sum_le _ _).trans
    simp [col, hu]
  rw [ite_eq_right he,zero_add]
  have hp : (w*conj z)^(m*r) = 1 := by
    rw [mul_pow,← map_pow,pow_mul z,(grid_mem hm).mp hz,one_pow,map_one,
      mul_comm m r,pow_mul,(grid_mem hr).mp hw,one_pow,one_mul]
  have hd : w*conj z ≠ 1 := by
    have h : z*conj z = 1 := by rw [Complex.mul_conj,Complex.normSq_eq_norm_sq,hu]; norm_num
    exact fun hh => he (mul_right_cancel₀ (by simp [grid_ne hm hz] : conj z ≠ 0) (h.trans hh.symm))
  simp only [PiLp.inner_apply,RCLike.inner_apply,col,map_pow,← mul_pow]
  apply (partial_period (Nat.mul_pos hm hr) hp hd n).trans
  exact_mod_cast (show m*r ≤ Q^2 by rw [sq]; exact Nat.mul_le_mul hmq hrq)

#print axioms ft_residual
#print axioms col_dot

/-- An elementary almost orthogonality bound, with an explicit cost per pair. -/
theorem synthesis_bound {s : Finset ℂ} {D : ℝ} (hd : 0 ≤ D)
    (h : ∀ z ∈ s, ∀ w ∈ s,
      ‖inner ℂ (col N z) (col N w)‖ ≤ (if z = w then (N:ℝ) else 0) + D)
    (a : ℂ → ℂ) :
    ‖∑ z ∈ s, a z • col N z‖^2 ≤ ((N:ℝ) + D*s.card) * ∑ z ∈ s, ‖a z‖^2 := by
  let v := ∑ z ∈ s, a z • col N z
  have he : ‖inner ℂ v v‖ = ‖v‖^2 := by
    rw [inner_self_eq_norm_sq_to_K,norm_pow]
    simp
  change ‖v‖^2 ≤ _
  rw [← he]
  unfold v
  rw [sum_inner]
  apply (norm_sum_le _ _).trans
  calc
    _ ≤ ∑ z ∈ s, ((N:ℝ)*‖a z‖^2 + D * ‖a z‖ * ∑ w ∈ s, ‖a w‖) := by
      refine sum_le_sum fun z hz => ?_
      rw [inner_sum]
      apply (norm_sum_le _ _).trans
      trans ∑ w ∈ s, ((if z = w then (N:ℝ)*‖a z‖^2 else 0) + D*‖a z‖*‖a w‖)
      · refine sum_le_sum fun w hw => ?_
        rw [inner_smul_left,inner_smul_right,norm_mul,norm_mul,Complex.norm_conj]
        have hle := mul_le_mul_of_nonneg_left (h z hz w hw) (show 0 ≤ ‖a z‖*‖a w‖ by positivity)
        rw [← mul_assoc]
        refine hle.trans (le_of_eq ?_)
        by_cases hzw : z = w
        · subst w; rw [ite_eq_left rfl,ite_eq_left rfl]; ring
        · rw [ite_eq_right hzw,ite_eq_right hzw]; ring
      · rw [sum_add_distrib,← mul_sum]
        simp [hz]
    _ = N*(∑ z ∈ s, ‖a z‖^2) + D*(∑ z ∈ s, ‖a z‖)^2 := by
      rw [sum_add_distrib,← mul_sum,← sum_mul,← mul_sum]
      ring
    _ ≤ _ := by
      have hcs := sum_mul_sq_le_sq_mul_sq s (fun _ => (1:ℝ)) (fun z => ‖a z‖)
      simp only [one_mul,one_pow,sum_const,nsmul_eq_mul,mul_one] at hcs
      rw [add_mul,mul_assoc D]
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hcs hd)

theorem bessel {s : Finset ℂ} {D : ℝ} (hd : 0 ≤ D) (hs : D*s.card ≤ (N:ℝ))
    (h : ∀ z ∈ s, ∀ w ∈ s,
      ‖inner ℂ (col N z) (col N w)‖ ≤ (if z = w then (N:ℝ) else 0) + D)
    {f : Vec N} (hf : Small f) : ∑ z ∈ s, ‖ft f z‖^2 ≤ 2*(N:ℝ)^2 := by
  let E := ∑ z ∈ s, ‖ft f z‖^2
  let a (z : ℂ) := conj (ft f z)
  let b := ∑ z ∈ s, a z • col N z
  have he : 0 ≤ E := sum_nonneg fun _ _ => sq_nonneg _
  have hdot : inner ℂ (cv f) b = (E:ℂ) := by
    unfold b E
    rw [inner_sum,Complex.ofReal_sum]
    apply sum_congr rfl
    intro z _
    rw [inner_smul_right,ft_inner,mul_comm]
    exact (Complex.mul_conj _).trans (by rw [Complex.normSq_eq_norm_sq])
  have hb : ‖b‖^2 ≤ (N+D*s.card)*E := by
    simpa only [b,a,E,Complex.norm_conj] using synthesis_bound hd h a
  have hsq := pow_le_pow_left₀ (norm_nonneg _) (norm_inner_le_norm (𝕜:=ℂ) (cv f) b) 2
  rw [hdot,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg he,mul_pow] at hsq
  have hle := hsq.trans (mul_le_mul (small_cv hf) hb (sq_nonneg _) (by positivity))
  change E ≤ _
  by_cases hp : 0 < E
  · apply le_of_mul_le_mul_right _ hp
    rw [← sq]
    refine hle.trans ?_
    rw [← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ he
    nlinarith [mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg N : (0:ℝ) ≤ N)]
  · exact (le_of_not_gt hp).trans (by positivity)

def spectrum (Q : ℕ) : Finset ℂ := (Icc 1 Q).biUnion grid

theorem spectrum_card (Q : ℕ) : (spectrum Q).card ≤ Q^2 := by
  apply card_biUnion_le.trans
  calc
    _ ≤ ∑ _ ∈ Icc 1 Q, Q := by
      refine sum_le_sum fun m hm => ?_
      obtain ⟨hp,hq⟩ := mem_Icc.mp hm
      rw [grid_card hp]
      exact hq
    _ = _ := by simp [Nat.card_Icc,sq]

theorem finite_sieve {Q : ℕ} (hq : Q^4 ≤ N) {f : Vec N} (hf : Small f) :
    ∑ z ∈ spectrum Q, ‖ft f z‖^2 ≤ 2*(N:ℝ)^2 := by
  have h : (Q:ℝ)^2 * (spectrum Q).card ≤ N := by
    have hh : Q^2 * (spectrum Q).card ≤ N := by
      apply (Nat.mul_le_mul_left _ (spectrum_card Q)).trans
      rwa [← pow_add]
    exact_mod_cast hh
  refine bessel (sq_nonneg _) h ?_ hf
  intro z hz w hw
  obtain ⟨m,hm,hz⟩ := mem_biUnion.mp hz
  obtain ⟨r,hr,hw⟩ := mem_biUnion.mp hw
  obtain ⟨hm,hq⟩ := mem_Icc.mp hm
  obtain ⟨hr,hq'⟩ := mem_Icc.mp hr
  exact col_dot hm hr hq hq' hz hw N

#print axioms finite_sieve

def limitQ (n : ℕ) := ⌊4*K n^2⌋₊

theorem limitQ_eventually : ∀ᶠ n : ℕ in atTop, limitQ n ^ 4 ≤ n := by
  have he : ((1/1000:ℝ)*(2:ℕ))*(4:ℕ) < (1:ℝ) := by norm_num
  filter_upwards [absorb (4^4) he, eventually_ge_atTop 1] with n h hn
  have h0 : 0 ≤ (n:ℝ) := by positivity
  rw [Real.rpow_mul_natCast h0,Real.rpow_mul_natCast h0,Real.rpow_one, ← mul_pow] at h
  have hq : (limitQ n:ℝ) ≤ 4*K n^2 := Nat.floor_le (by positivity)
  exact_mod_cast (pow_le_pow_left₀ (by positivity) hq 4).trans h

theorem limitQ_le {n : ℕ} (hq : limitQ n ^ 4 ≤ n) : limitQ n ≤ n :=
  (Nat.le_self_pow (by decide : 4 ≠ 0) _).trans hq

theorem modulus_le {z : Pair} (hz : z ∈ slopes N) : modulus z ≤ limitQ N :=
  Nat.le_floor (slope_bounds hz).2.2.le

theorem grid_subset {z : Pair} (hz : z ∈ slopes N) :
    grid (modulus z) ⊆ spectrum (limitQ N) :=
  fun _ hw => mem_biUnion.mpr ⟨_,mem_Icc.mpr ⟨(slope_bounds hz).1,modulus_le hz⟩,hw⟩

theorem spectrum_unit {Q : ℕ} {w : ℂ} (hw : w ∈ spectrum Q) :
    ‖w‖ = 1 ∧ 0 < orderOf w := by
  obtain ⟨m,hm,hw⟩ := mem_biUnion.mp hw
  have hp : 0 < m := (mem_Icc.mp hm).1
  exact ⟨grid_unit hp hw, Nat.pos_of_dvd_of_pos (orderOf_dvd_of_pow_eq_one
    ((grid_mem hp).mp hw)) hp⟩

def countGrid (n : ℕ) (w : ℂ) :=
  ((slopes n).filter (fun z => w ∈ grid (modulus z))).card

theorem grid_count {n : ℕ} {U : ℝ} (hu : 0 ≤ U) (hc : Cap n U)
    (hq : limitQ n ≤ n) {w : ℂ} (hw : w ∈ spectrum (limitQ n)) :
    (orderOf w:ℝ) * countGrid n w ≤ 10*U*limitQ n := by
  let s := (slopes n).filter fun z => w ∈ grid (modulus z)
  let q := orderOf w
  have hp : 0 < q := (spectrum_unit hw).2
  have aux (z : Pair) (hz : z ∈ s) :
      0 < modulus z ∧ modulus z ≤ limitQ n ∧ q ∣ modulus z := by
    obtain ⟨hs,hr⟩ := mem_filter.mp hz
    have hm := (slope_bounds hs).1
    exact ⟨hm,modulus_le hs,orderOf_dvd_of_pow_eq_one ((grid_mem hm).mp hr)⟩
  let t := Icc 1 (limitQ n / q)
  let g (z : Pair) := modulus z / q
  have he (z : Pair) (hz : z ∈ s) : q*g z = modulus z := Nat.mul_div_cancel' (aux z hz).2.2
  have hmap : Set.MapsTo g (s : Set Pair) (t : Set ℕ) := by
    intro z hz
    obtain ⟨hm,hl,hd⟩ := aux z hz
    exact mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd hm hd) hp,Nat.div_le_div_right hl⟩
  have hcard : (s.card:ℝ) ≤ (t.card:ℝ) * (10*U) := by
    rw [card_eq_sum_card_fiberwise hmap,Nat.cast_sum]
    apply (sum_le_card_nsmul t _ (10*U) ?_).trans (by rw [nsmul_eq_mul])
    intro d hd
    have h1 : 0 < q*d := Nat.mul_pos hp (mem_Icc.mp hd).1
    have h2 : q*d ≤ limitQ n := by
      rw [mul_comm]
      exact (Nat.le_div_iff_mul_le hp).mp (mem_Icc.mp hd).2
    have hsub : (s.filter fun z => g z = d) ⊆ (slopes n).filter fun z => modulus z = q*d := by
      intro z hz
      obtain ⟨hs,hg⟩ := mem_filter.mp hz
      exact mem_filter.mpr ⟨(mem_filter.mp hs).1,by rw [← hg,he z hs]⟩
    have hbound := (card_le_card hsub).trans (norm_card h1 n)
    have hh := hc (q*d) h1 (by omega)
    exact le_trans (by exact_mod_cast hbound : (((s.filter fun z => g z = d).card):ℝ) ≤
      10 * ((q*d).divisors.card:ℝ)) (by linarith)
  have ht : q*t.card ≤ limitQ n := by
    simp only [t,Nat.card_Icc,Nat.add_sub_cancel]
    exact Nat.mul_div_le _ _
  calc
    _ ≤ (q:ℝ) * ((t.card:ℝ) * (10*U)) := mul_le_mul_of_nonneg_left hcard (by positivity)
    _ = 10*U*((q:ℝ)*t.card) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (by exact_mod_cast ht) (by positivity)

#print axioms grid_count

def low (M : ℝ) (w : ℂ) := if (orderOf w:ℝ) ≤ M then (orderOf w:ℝ)⁻¹ else 0

theorem low_sum (Q : ℕ) {M : ℝ} (hM : 0 ≤ M) :
    ∑ w ∈ spectrum Q, low M w ≤ M := by
  let t := (spectrum Q).filter fun w => (orderOf w:ℝ) ≤ M
  have hmap (w : ℂ) (hw : w ∈ t) : orderOf w ∈ Icc 1 ⌊M⌋₊ := by
    obtain ⟨hs,hm⟩ := mem_filter.mp hw
    exact mem_Icc.mpr ⟨(spectrum_unit hs).2,Nat.le_floor hm⟩
  unfold low
  rw [← sum_filter,← sum_fiberwise_of_maps_to hmap]
  calc
    _ ≤ ∑ _q ∈ Icc 1 ⌊M⌋₊, (1:ℝ) := by
      refine sum_le_sum fun q hq => ?_
      have hpos : 0 < q := (mem_Icc.mp hq).1
      let v := t.filter fun w => orderOf w = q
      have hsub : v ⊆ grid q := by
        intro w hw
        apply (grid_mem hpos).mpr
        rw [← (mem_filter.mp hw).2,pow_orderOf_eq_one]
      have hcard : v.card ≤ q := (card_le_card hsub).trans (grid_card hpos).le
      trans ∑ _w ∈ v, (q:ℝ)⁻¹
      · apply le_of_eq
        exact sum_congr rfl fun w hw => by rw [(mem_filter.mp hw).2]
      · rw [sum_const,nsmul_eq_mul,← div_eq_mul_inv, div_le_iff₀ (by positivity),one_mul]
        exact_mod_cast hcard
    _ ≤ _ := by simpa [Nat.card_Icc] using Nat.floor_le hM

theorem weight_at {n : ℕ} {U M : ℝ} (hu : 0 ≤ U) (hc : Cap n U)
    (hq : limitQ n ≤ n) (hM : 0 < M) (f : Vec n) {w : ℂ} (hw : w ∈ spectrum (limitQ n))
    (hb : M*‖ft f w‖ ≤ (n:ℝ)) :
    M * ((countGrid n w:ℝ) * ‖ft f w‖^2) ≤
      (10*U*limitQ n) * (‖ft f w‖^2 + ((n:ℝ)^2/M)*low M w) := by
  have hd := grid_count hu hc hq hw
  have hp : 0 < (orderOf w:ℝ) := by exact_mod_cast (spectrum_unit hw).2
  have hl : 0 ≤ low M w := by unfold low; split <;> positivity
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hd (by positivity))
  by_cases h : (orderOf w:ℝ) ≤ M
  · have hsq := pow_le_pow_left₀ (by positivity) hb 2
    have hb' : M * ‖ft f w‖^2 ≤ (n:ℝ)^2 / M := by
      rw [le_div_iff₀ hM]
      convert hsq using 1
      ring
    rw [low,ite_eq_left h,mul_add]
    refine le_add_of_nonneg_of_le (by positivity) ?_
    calc
      _ = (countGrid n w:ℝ) * (M * ‖ft f w‖^2) := by ring
      _ ≤ (countGrid n w:ℝ) * ((n:ℝ)^2 / M) :=
        mul_le_mul_of_nonneg_left hb' (by positivity)
      _ = _ := by field_simp
  · rw [low,ite_eq_right h,mul_zero,add_zero,← mul_assoc]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_of_not_ge h) (by positivity)) (by positivity)

def energy (m : ℕ) (f : Vec N) := ∑ w ∈ grid m, ‖ft f w‖^2

theorem sum_energy (f : Vec N) :
    ∑ z ∈ slopes N, energy (modulus z) f =
    ∑ w ∈ spectrum (limitQ N), (countGrid N w:ℝ)*‖ft f w‖^2 := by
  unfold countGrid
  have he (w : ℂ) :
      (((slopes N).filter (fun z => w ∈ grid (modulus z))).card:ℝ)*‖ft f w‖^2 =
      ∑ z ∈ slopes N, if w ∈ grid (modulus z) then ‖ft f w‖^2 else 0 := by
    rw [← sum_filter,sum_const,nsmul_eq_mul]
  simp_rw [he]
  rw [sum_comm (s := spectrum (limitQ N))]
  refine sum_congr rfl fun z hz => ?_
  rw [← sum_filter,filter_mem_eq_inter,inter_eq_right.mpr (grid_subset hz)]
  rfl

theorem energy_bound {n : ℕ} {U M : ℝ} (hu : 0 ≤ U) (hc : Cap n U)
    (hq : limitQ n ^ 4 ≤ n) (hM : 0 < M) {f : Vec n} (hf : Small f)
    (hb : ∀ w : ℂ, ‖w‖ = 1 → M*‖ft f w‖ ≤ (n:ℝ)) :
    M * (∑ z ∈ slopes n, energy (modulus z) f) ≤ 120*U*K n^2*(n:ℝ)^2 := by
  rw [sum_energy,mul_sum]
  have hsum := sum_le_sum (s := spectrum (limitQ n)) fun w hw =>
    weight_at hu hc (limitQ_le hq) hM f hw (hb w (spectrum_unit hw).1)
  apply hsum.trans
  rw [← mul_sum,sum_add_distrib,← mul_sum]
  have hle := add_le_add (finite_sieve hq hf) (mul_le_mul_of_nonneg_left
      (low_sum (limitQ n) hM.le) (by positivity : 0 ≤ (n:ℝ)^2/M))
  rw [div_mul_cancel₀ _ hM.ne'] at hle
  have hl : (limitQ n:ℝ) ≤ 4*K n^2 := Nat.floor_le (by positivity)
  apply (mul_le_mul_of_nonneg_left hle (by positivity : 0 ≤ 10*U*limitQ n)).trans
  apply (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hl
    (show 0 ≤ 10*U by positivity)) (by positivity)).trans
  exact le_of_eq (by ring)

#print axioms energy_bound

theorem ft_small {f : Vec N} (hf : Small f) {w : ℂ} (hw : ‖w‖ = 1) :
    ‖ft f w‖ ≤ (N:ℝ) := by
  unfold ft
  apply (norm_sum_le _ _).trans
  simpa [norm_mul,hw,absSum] using absSum_le hf

theorem row_young {z : Pair} (hz : z ∈ slopes N) (a b : Vec N)
    {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    2*s*t*(K N)^2*|row z a b| ≤ s^2*energy (modulus z) a + t^2*energy (modulus z) b := by
  have hm := (slope_bounds hz).1
  have hl := (slope_bounds hz).2.1
  have he := congrArg norm (row_ft hz a b)
  rw [norm_mul,Complex.norm_natCast,Complex.norm_real,Real.norm_eq_abs] at he
  have hsum := he.le.trans (norm_sum_le _ _)
  rw [mul_assoc (2*s*t)]
  apply (mul_le_mul_of_nonneg_left
    ((mul_le_mul_of_nonneg_right hl (abs_nonneg _)).trans hsum) (by positivity : 0 ≤ 2*s*t)).trans
  obtain ⟨hk,hj⟩ := slope_units hz
  unfold energy
  rw [← grid_perm hm hk (fun w => ‖ft a w‖^2),
      ← grid_perm hm hj.neg_right (fun w => ‖ft b w‖^2), mul_sum,mul_sum,mul_sum,← sum_add_distrib]
  refine sum_le_sum fun w _ => ?_
  rw [norm_mul]
  nlinarith only [sq_nonneg (s*‖ft a (w^z.1)‖ - t*‖ft b (w^(-z.2))‖)]

def EBound (n : ℕ) (U s : ℝ) (f : Vec n) : Prop :=
  s^2 * (∑ z ∈ slopes n, energy (modulus z) f) ≤ 120*U*K n^2*(n:ℝ)^2

theorem first_young {n : ℕ} (hn : 0 < n) {U : ℝ} (hu : 0 ≤ U) (hc : Cap n U)
    (hk : 8 ≤ K n) {a b : Vec n} {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t)
    (ha : EBound n U s a) (hb : EBound n U t b) :
    s*t*|two (sample n) a b| ≤ 480*U^2 := by
  have hlow := sample_lower n hn hk hu hc
  have hp : 0 < ((sample n).card:ℝ) := by
    by_contra! h
    have := mul_nonpos_of_nonneg_of_nonpos (by positivity : 0 ≤ 4*U) h
    exact (by positivity : 0 < (n:ℝ)^2).not_ge (hlow.trans this)
  have hpair : 2*s*t*K n^2*|∑ z ∈ slopes n, row z a b| ≤
      120*U*K n^2*(n:ℝ)^2 + 120*U*K n^2*(n:ℝ)^2 := by
    apply (mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs _ _) (by positivity : 0 ≤ 2*s*t*K n^2)).trans
    rw [mul_sum]
    apply (sum_le_sum (s := slopes n) fun z hz => row_young hz a b hs ht).trans
    rw [sum_add_distrib,← mul_sum,← mul_sum]
    exact add_le_add ha hb
  rw [lattice_formula hn,abs_div,abs_of_pos hp,← mul_div_assoc,div_le_iff₀ hp]
  have hkp : 0 < K n := by linarith
  apply le_of_mul_le_mul_left _ (show 0 < 2*K n^2 by positivity)
  calc
    _ = 2*s*t*K n^2*|∑ z ∈ slopes n, row z a b| := by ring
    _ ≤ _ := hpair
    _ = (240*U*K n^2)*(n:ℝ)^2 := by ring
    _ ≤ 240*U*K n^2*(4*U*((sample n).card:ℝ)) :=
      mul_le_mul_of_nonneg_left hlow (by positivity)
    _ = _ := by ring

#print axioms first_young

theorem continuity_proved : ContinuityGoal := by
  intro ε hε
  have ht : Tendsto K atTop atTop :=
    (tendsto_rpow_atTop (show (0:ℝ)<1/1000 by norm_num)).comp tendsto_natCast_atTop_atTop
  have he : ε/20*(2:ℕ) < ε/2 + -ε/3 := by push_cast; linarith
  filter_upwards [ht.eventually (eventually_ge_atTop 8),limitQ_eventually,
    cap_eventually (show 0 < ε/20 by positivity),absorb 480 he,eventually_ge_atTop 1]
    with n hk hq hc h hn
  have hp : 0 < (n:ℝ) := by exact_mod_cast hn
  have hu : 0 ≤ (n:ℝ)^(ε/20) := by positivity
  have hs : 0 < (n:ℝ)^(ε/2) := by positivity
  rw [Real.rpow_mul_natCast hp.le,Real.rpow_add hp] at h
  intro a b ha hb
  have ha' : EBound n ((n:ℝ)^(ε/20)) ((n:ℝ)^(ε/2)) a := by
    unfold EBound
    rw [← Real.rpow_mul_natCast hp.le,show ε/2*(↑(2:ℕ):ℝ) = ε by push_cast; ring]
    exact energy_bound hu hc hq (by positivity) ha.1 (fun _ hw => ft_residual ha hw)
  have hb' : EBound n ((n:ℝ)^(ε/20)) 1 b := by
    unfold EBound
    rw [one_pow]
    exact energy_bound hu hc hq one_pos hb (fun _ hw => by rw [one_mul]; exact ft_small hb hw)
  constructor
  · have hh := (first_young hn hu hc hk hs.le zero_le_one ha' hb').trans h
    rw [mul_one] at hh
    exact le_of_mul_le_mul_left hh hs
  · have hh := (first_young hn hu hc hk zero_le_one hs.le hb' ha').trans h
    rw [one_mul] at hh
    exact le_of_mul_le_mul_left hh hs

#print axioms continuity_proved
#check @continuity_proved

/- A lower bound from split primes. We use a shorter norm interval (P,3P]. -/
def splitBelow (X : ℝ) : Finset ℕ :=
  (Ioc 0 ⌊X⌋₊).filter fun p => p.Prime ∧ p ≡ 1 [MOD 4]

def splitBand (n : ℕ) := splitBelow (3*K n^2) \ splitBelow (K n^2)

def thetaOne (x : ℝ) := ∑ p ∈ splitBelow x, Real.log p

open scoped Topology in
theorem theta_limit : Tendsto (fun x => thetaOne x / x) atTop (𝓝 ((2:ℝ)⁻¹)) := by
  have h := Chebyshev.tendsto_sum_log_prime_modEq_div_atTop
    (show Nat.Coprime 1 4 by decide)
  rw [show Nat.totient 4 = 2 by decide] at h
  simpa [thetaOne,splitBelow] using h

theorem band_info {n p : ℕ} (hp : p ∈ splitBand n) :
    Nat.Prime p ∧ p % 4 = 1 ∧ K n^2 < (p:ℝ) ∧ (p:ℝ) ≤ 3*K n^2 ∧ p ≤ limitQ n := by
  obtain ⟨h1,h2⟩ := mem_sdiff.mp hp
  obtain ⟨hx,hy⟩ := mem_filter.mp h1
  obtain ⟨hp0,hp1⟩ := mem_Ioc.mp hx
  have hlt : K n^2 < (p:ℝ) := by
    by_contra! hle
    exact h2 (mem_filter.mpr ⟨mem_Ioc.mpr ⟨hp0,Nat.le_floor hle⟩,hy⟩)
  have hle : (p:ℝ) ≤ 3*K n^2 := (Nat.le_floor_iff (by positivity)).mp hp1
  exact ⟨hy.1,hy.2,hlt,hle,Nat.le_floor (by nlinarith [sq_nonneg (K n)])⟩

theorem theta_difference :
    ∀ᶠ n : ℕ in atTop, K n^2 ≤ 3 * (thetaOne (3*K n^2) - thetaOne (K n^2)) := by
  have ht : Tendsto K atTop atTop :=
    (tendsto_rpow_atTop (show (0:ℝ)<1/1000 by norm_num)).comp tendsto_natCast_atTop_atTop
  have ht' : Tendsto (fun n => K n^2) atTop atTop :=
    (tendsto_pow_atTop (by decide : (2:ℕ) ≠ 0)).comp ht
  have hl := theta_limit.eventually_const_lt (show (1:ℝ)/3 < (2:ℝ)⁻¹ by norm_num)
  have hu := theta_limit.eventually_lt_const (show (2:ℝ)⁻¹ < 2/3 by norm_num)
  filter_upwards [ht'.eventually hu,(ht'.const_mul_atTop (by norm_num : (0:ℝ)<3)).eventually hl,
    ht.eventually (eventually_gt_atTop 0)] with n h1 h2 hp
  have hx : 0 < K n^2 := by positivity
  have hh := (div_lt_iff₀ hx).mp h1
  have hj := (lt_div_iff₀ (show 0 < 3*K n^2 by positivity)).mp h2
  linarith

theorem prime_supply :
    ∀ᶠ n : ℕ in atTop, K n^2 ≤ 3 * (splitBand n).card * Real.log n := by
  filter_upwards [theta_difference,limitQ_eventually] with n h hq
  have hsub : splitBelow (K n^2) ⊆ splitBelow (3*K n^2) := by
    intro p hp
    obtain ⟨hx,hy⟩ := mem_filter.mp hp
    obtain ⟨ha,hb⟩ := mem_Ioc.mp hx
    exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨ha,hb.trans
      (Nat.floor_mono (by nlinarith [sq_nonneg (K n)]))⟩,hy⟩
  have hsum : ∑ p ∈ splitBand n, Real.log p ≤ (splitBand n).card * Real.log n := by
    apply (sum_le_card_nsmul _ _ _ ?_).trans (by rw [nsmul_eq_mul])
    intro p hp
    obtain ⟨hp,_,_,_,hb⟩ := band_info hp
    exact Real.log_le_log (by exact_mod_cast hp.pos) (by exact_mod_cast hb.trans (limitQ_le hq))
  have he : (∑ p ∈ splitBand n, Real.log p) + thetaOne (K n^2) = thetaOne (3*K n^2) :=
    sum_sdiff hsub
  linarith

#print axioms theta_limit
#print axioms prime_supply

theorem prime_rep_coprime {p a b : ℕ} (hp : p.Prime) (he : a^2+b^2 = p) :
    Nat.gcd a b = 1 := by
  have hsq : Nat.gcd a b ^ 2 ∣ p := by
    rw [← he]
    exact dvd_add (pow_dvd_pow_of_dvd (Nat.gcd_dvd_left ..) _)
      (pow_dvd_pow_of_dvd (Nat.gcd_dvd_right ..) _)
  have hd : Nat.gcd a b ∣ p := dvd_trans (dvd_pow_self _ (by decide : 2 ≠ 0)) hsq
  rcases hp.eq_one_or_self_of_dvd _ hd with h | h
  · exact h
  · rw [h] at hsq
    have hle := Nat.le_of_dvd hp.pos hsq
    nlinarith [hp.two_le]

theorem prime_slope {n p : ℕ} (hp : p ∈ splitBand n) :
    ∃ z ∈ slopes n, modulus z = p := by
  classical
  obtain ⟨hpr,hmod,hlo,hhi,_⟩ := band_info hp
  let : Fact p.Prime := ⟨hpr⟩
  obtain ⟨a,b,he⟩ := Nat.Prime.sq_add_sq (show p % 4 ≠ 3 by omega)
  have hd := prime_rep_coprime hpr he
  let z : Pair := ((a:ℤ),(b:ℤ))
  have hm : modulus z = p := by
    apply Int.ofNat_injective
    change (modulus z:ℤ) = (p:ℤ)
    rw [modulus_int]
    simp only [z]
    exact_mod_cast he
  have hl : lengthSq z = (p:ℝ) := by rw [← modulus_real,hm]
  have hj : b ≠ 0 := by
    intro hb
    subst b
    simp only [Nat.gcd_zero_right] at hd
    subst a
    norm_num at he
    exact hpr.ne_one he.symm
  have hab : a ≠ b := by
    intro h
    subst b
    omega
  have hreg : regular z := by
    unfold regular z
    simp only
    omega
  have hcop : Int.gcd z.1 z.2 = 1 := by simpa only [z,Int.gcd_natCast_natCast] using hd
  have htop : lengthSq z < (2*K n)^2 := by
    have hh : 0 < (p:ℝ) := by exact_mod_cast hpr.pos
    nlinarith
  have hk : 0 ≤ K n := by unfold K; positivity
  have hbox : z ∈ box (2*⌊K n⌋₊+2) := by
    refine mem_product.mpr ⟨side_mem ?_ hk,side_mem ?_ hk⟩
    · exact (le_add_of_nonneg_right (sq_nonneg _)).trans htop.le
    · exact (le_add_of_nonneg_left (sq_nonneg _)).trans htop.le
  exact ⟨z,mem_filter.mpr ⟨hbox,hreg,hcop,hl.symm ▸ hlo.le,htop⟩,hm⟩

theorem indicator_ft {A : Finset ℕ} (ha : A ⊆ Icc 1 N) :
    ft (indicator N A) 1 = (A.card:ℂ) := by
  let t := (univ : Finset (Fin N)).filter fun i => i.val+1 ∈ A
  have he : t.card = A.card := by
    refine card_bij (fun i _ => i.val+1) (fun _ hi => (mem_filter.mp hi).2) ?_ ?_
    · intro i _ j _ h
      exact Fin.ext (by omega)
    · intro k hk
      obtain ⟨hl,hu⟩ := mem_Icc.mp (ha hk)
      let i : Fin N := ⟨k-1,by omega⟩
      have h : i.val + 1 = k := by unfold i; simp; omega
      exact ⟨i,mem_filter.mpr ⟨mem_univ _,by rwa [h]⟩,h⟩
  simp [ft,indicator,apply_ite (fun x : ℝ => (x:ℂ)),sum_boole,← he,t]

def nontrivialGrid (m : ℕ) := (grid m).erase 1

theorem grid_one {m : ℕ} (hm : 0 < m) : 1 ∈ grid m := (grid_mem hm).mpr (one_pow m)

theorem energy_erase {m : ℕ} (hm : 0 < m) {k : ℤ} (hk : IsCoprime (m:ℤ) k) (a : Vec N) :
    ∑ w ∈ nontrivialGrid m, ‖ft a (w ^ k)‖^2 =
    ∑ w ∈ nontrivialGrid m, ‖ft a w‖^2 := by
  apply (add_left_inj (‖ft a 1‖^2)).mp
  have h := sum_erase_add (grid m) (fun w => ‖ft a (w ^ k)‖^2) (grid_one hm)
  rw [one_zpow,grid_perm hm hk (fun w => ‖ft a w‖^2)] at h
  exact h.trans (sum_erase_add _ _ (grid_one hm)).symm

theorem indicator_row_nonneg (A : Finset ℕ) (z : Pair) :
    0 ≤ row z (indicator N A) (indicator N A) := by
  apply sum_nonneg
  intro i _
  apply sum_nonneg
  intro j _
  simp only [indicator, PiLp.toLp_apply]
  split_ifs <;> norm_num

#print axioms prime_slope

theorem indicator_row {A : Finset ℕ} (ha : A ⊆ Icc 1 N) {z : Pair} (hz : z ∈ slopes N) :
    (A.card:ℝ)^2 ≤ 4*K N^2*row z (indicator N A) (indicator N A) +
      ∑ w ∈ nontrivialGrid (modulus z), ‖ft (indicator N A) w‖^2 := by
  let a := indicator N A
  let S := nontrivialGrid (modulus z)
  let part (w : ℂ) := ft a (w^z.1) * ft a (w^(-z.2))
  have hm := (slope_bounds hz).1
  have h0 : part 1 = (A.card:ℂ)^2 := by simp [part, a,indicator_ft ha,sq]
  have hrow : (modulus z:ℂ)*(row z a a:ℂ) = (∑ w ∈ S, part w) + (A.card:ℂ)^2 :=
    (row_ft hz a a).trans ((sum_erase_add _ part (grid_one hm)).symm.trans (by rw [h0]; rfl))
  have hre := congrArg Complex.re hrow
  rw [← Complex.ofReal_natCast,← Complex.ofReal_natCast,← Complex.ofReal_mul,
    ← Complex.ofReal_pow,Complex.add_re,Complex.ofReal_re,Complex.ofReal_re] at hre
  have hr : -(∑ w ∈ S, part w).re ≤ ∑ w ∈ S, ‖part w‖ := by
    rw [← Complex.neg_re]
    apply (Complex.re_le_norm _).trans
    rw [norm_neg]
    exact norm_sum_le _ _
  have hu : ∑ w ∈ S, ‖part w‖ ≤ ∑ w ∈ S, ‖ft a w‖^2 := by
    obtain ⟨hk,hj⟩ := slope_units hz
    have hsum : 2 * (∑ w ∈ S, ‖part w‖) ≤
        (∑ w ∈ S, ‖ft a (w^z.1)‖^2) + ∑ w ∈ S, ‖ft a (w^(-z.2))‖^2 := by
      rw [mul_sum,← sum_add_distrib]
      refine sum_le_sum fun w _ => ?_
      unfold part
      rw [norm_mul]
      nlinarith [sq_nonneg (‖ft a (w^z.1)‖ - ‖ft a (w^(-z.2))‖)]
    unfold S at hsum ⊢
    rw [energy_erase hm hk,energy_erase hm hj.neg_right] at hsum
    linarith
  have hle := mul_le_mul_of_nonneg_right (slope_bounds hz).2.2.le (indicator_row_nonneg (N:=N) A z)
  change (A.card:ℝ)^2 ≤ 4*K N^2*row z a a + ∑ w ∈ S, ‖ft a w‖^2
  change (modulus z:ℝ)*row z a a ≤ 4*K N^2*row z a a at hle
  linarith only [hre,hr,hu,hle]

#print axioms indicator_row

theorem prime_order {p : ℕ} (hp : p.Prime) {w : ℂ} (hw : w ∈ nontrivialGrid p) :
    orderOf w = p := by
  obtain ⟨hn,hz⟩ := mem_erase.mp hw
  have hd := orderOf_dvd_of_pow_eq_one ((grid_mem hp.pos).mp hz)
  rcases hp.eq_one_or_self_of_dvd _ hd with he | he
  · have h := pow_orderOf_eq_one w
    rw [he,pow_one] at h
    exact (hn h).elim
  · exact he

theorem error_sum {n : ℕ} (hq : limitQ n ^ 4 ≤ n) {a : Vec n} (ha : Small a) :
    ∑ p ∈ splitBand n, ∑ w ∈ nontrivialGrid p, ‖ft a w‖^2 ≤ 2*(n:ℝ)^2 := by
  have hd : (splitBand n : Set ℕ).PairwiseDisjoint nontrivialGrid := by
    intro p hp r hr hne
    apply Finset.disjoint_left.mpr
    intro w h1 h2
    exact hne ((prime_order (band_info hp).1 h1).symm.trans (prime_order (band_info hr).1 h2))
  have hsub : (splitBand n).biUnion nontrivialGrid ⊆ spectrum (limitQ n) := by
    intro w hw
    obtain ⟨p,hp,hw⟩ := mem_biUnion.mp hw
    obtain ⟨hpr,_,_,_,hq'⟩ := band_info hp
    exact mem_biUnion.mpr ⟨p,mem_Icc.mpr ⟨hpr.pos,hq'⟩,(mem_erase.mp hw).2⟩
  rw [← sum_biUnion hd]
  exact (sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => sq_nonneg _)).trans
    (finite_sieve hq ha)

theorem prime_rows {n : ℕ} (hq : limitQ n ^ 4 ≤ n) {A : Finset ℕ} (hA : A ⊆ Icc 1 n) :
    (splitBand n).card * (A.card:ℝ)^2 ≤
      4*K n^2*(∑ z ∈ slopes n, row z (indicator n A) (indicator n A)) + 2*(n:ℝ)^2 := by
  let a := indicator n A
  let z (p : ℕ) : Pair := if h : p ∈ splitBand n then (prime_slope h).choose else (0,0)
  have hx (p : ℕ) (hp : p ∈ splitBand n) : z p ∈ slopes n ∧ modulus (z p) = p := by
    dsimp only [z]
    rw [dite_eq_left hp]
    exact (prime_slope hp).choose_spec
  have hi : Set.InjOn z ↑(splitBand n) := by
    intro p hp r hr he
    rw [← (hx p hp).2,← (hx r hr).2,he]
  have him : (splitBand n).image z ⊆ slopes n :=
    image_subset_iff.mpr fun p hp => (hx p hp).1
  have hr : ∑ p ∈ splitBand n, row (z p) a a ≤ ∑ t ∈ slopes n, row t a a := by
    rw [← sum_image hi (f := fun t => row t a a)]
    exact sum_le_sum_of_subset_of_nonneg him (fun t _ _ => indicator_row_nonneg A t)
  have hl (p : ℕ) (hp : p ∈ splitBand n) :
      (A.card:ℝ)^2 ≤ 4*K n^2*row (z p) a a + ∑ w ∈ nontrivialGrid p, ‖ft a w‖^2 := by
    have h := indicator_row hA (hx p hp).1
    rw [(hx p hp).2] at h
    exact h
  have hh := sum_le_sum hl
  rw [sum_const,nsmul_eq_mul,sum_add_distrib,← mul_sum] at hh
  exact hh.trans (add_le_add (mul_le_mul_of_nonneg_left hr (by positivity))
    (error_sum hq (small_indicator A)))

theorem box_upper {r : ℝ} (hr : 1 ≤ r) :
    ((box (2*⌊r⌋₊+2)).card:ℝ) ≤ (9*r)^2 := by
  rw [box,card_product,side_card,Nat.cast_mul,← sq]
  apply pow_le_pow_left₀ (by positivity)
  push_cast
  linarith [Nat.floor_le (show 0 ≤ r by linarith)]

theorem sample_upper (n : ℕ) (hn : 0 < n) :
    ((sample n).card:ℝ) ≤ 6561*(n:ℝ)^2 := by
  classical
  have h : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have hk : 1 ≤ K n := Real.one_le_rpow h (by norm_num)
  have hr : 1 ≤ radius n := Real.one_le_rpow h (by norm_num)
  have hs : ((slopes n).card:ℝ) ≤ (9*K n)^2 :=
    (Nat.cast_le.mpr (card_le_card (filter_subset _ _))).trans (box_upper hk)
  have hl : ((lifts n).card:ℝ) ≤ (9*radius n)^2 :=
    (Nat.cast_le.mpr (card_le_card (filter_subset _ _))).trans (box_upper hr)
  rw [sample,card_map,card_product,Nat.cast_mul]
  apply (mul_le_mul hs hl (by positivity) (by positivity)).trans
  exact le_of_eq (by rw [show (9*K n)^2*(9*radius n)^2 = 6561*(K n*radius n)^2 by ring,
    scale_product n hn])

#print axioms prime_rows
#print axioms sample_upper

theorem sample_positive {n : ℕ} (hn : 0 < n) (hk : 8 ≤ K n) {U : ℝ}
    (hu : 0 ≤ U) (hc : Cap n U) : 0 < ((sample n).card:ℝ) := by
  have hl := sample_lower n hn hk hu hc
  by_contra! h
  have hh := mul_nonpos_of_nonneg_of_nonpos (by positivity : 0 ≤ 4*U) h
  exact (by positivity : 0 < (n:ℝ)^2).not_ge (hl.trans hh)

theorem prime_algebra {P n a r L H W T : ℝ}
    (hp : 0 < P) (hn : 0 < n) (hl : 0 < L) (hW : 0 < W) (ht : 0 ≤ T)
    (hs : P ≤ 3*r*L) (hr : r*a^2 ≤ 4*P*T + 2*n^2) (hw : W ≤ 6561*n^2)
    (he : H = T/W) :
    (1/78732:ℝ)*(a/n)^2/L - (1/13122:ℝ)*P⁻¹ ≤ H := by
  have hh : 0 ≤ H := by rw [he]; positivity
  have ht' : T ≤ H * (6561*n^2) := by
    calc
      _ = H * W := by rw [he,div_mul_cancel₀ _ hW.ne']
      _ ≤ _ := mul_le_mul_of_nonneg_left hw hh
  have h2 : P/(3*L) ≤ r := (div_le_iff₀ (by positivity)).mpr (by linarith)
  have h3 := (mul_le_mul_of_nonneg_right h2 (sq_nonneg a)).trans hr
  have h4 := h3.trans (add_le_add (mul_le_mul_of_nonneg_left ht' (by positivity)) le_rfl)
  apply le_of_mul_le_mul_left _ (show 0 < 26244*P*n^2 by positivity)
  calc
    _ = P/(3*L)*a^2 - 2*n^2 := by field_simp; ring
    _ ≤ 4*P*(H*(6561*n^2)) := by linarith only [h4]
    _ = _ := by ring

theorem prime_proved : PrimeGoal := by
  refine ⟨1/78732,1/13122,by norm_num,by norm_num,?_⟩
  have ht : Tendsto K atTop atTop :=
    (tendsto_rpow_atTop (show (0:ℝ)<1/1000 by norm_num)).comp tendsto_natCast_atTop_atTop
  filter_upwards [prime_supply,limitQ_eventually,ht.eventually (eventually_ge_atTop 8),
    cap_eventually (by norm_num : (0:ℝ)<1), eventually_gt_atTop 1]
    with n hs hq hk hc hn
  have hn1 : 0 < n := by omega
  have hn2 : 1 < (n:ℝ) := by exact_mod_cast hn
  have hp : 0 < K n := by linarith
  have hw := sample_positive hn1 hk (by positivity) hc
  have he : (n:ℝ)^(-(1/500:ℝ)) = (K n^2)⁻¹ := by
    unfold K
    rw [Real.rpow_neg (by positivity),← Real.rpow_mul_natCast (by positivity)]
    norm_num
  intro A hA
  rw [he]
  exact prime_algebra (by positivity : 0 < K n^2) (by positivity) (Real.log_pos hn2) hw
    (sum_nonneg fun z _ => indicator_row_nonneg A z) hs (prime_rows hq hA)
    (sample_upper n hn1) (lattice_formula hn1 _ _)

#print axioms prime_proved
#check @prime_proved

/- Two input proofs are still required. The last two statements are implications,
   and neither can be applied to the question without those proofs. -/
theorem power_bound (I : InverseGoal)
    (B : ModelGoal) : Target :=
  from_model prime_proved continuity_proved fibers_proved I B

theorem problem_773 (I : InverseGoal)
    (B : ModelGoal) : ¬ AlmostFull :=
  negative_answer (power_bound I B)

#print axioms power_bound
#print axioms problem_773
#check @power_bound
#check @problem_773

/- Exact symmetries of the full sampled law, including all support cutoffs. -/
def flipSlope (p : Label) : Label := ⟨p.k,-p.j,p.h,p.b⟩
def flipLift (p : Label) : Label := ⟨p.k,p.j,p.b,p.h⟩

theorem sample_iff (p : Label) :
    p ∈ sample N ↔ (p.k,p.j) ∈ slopes N ∧ (p.h,p.b) ∈ lifts N := by
  constructor
  · intro hp
    obtain ⟨⟨⟨k,j⟩,h,b⟩,hm,rfl⟩ := mem_map.mp hp
    exact mem_product.mp hm
  · intro h
    exact mem_map.mpr ⟨((p.k,p.j),(p.h,p.b)),mem_product.mpr h,rfl⟩

theorem sample_flipSlope {p : Label} (hp : p ∈ sample N) : flipSlope p ∈ sample N := by
  classical
  obtain ⟨hs,hl⟩ := (sample_iff _).mp hp
  obtain ⟨hb,hr,hg,hlo,hhi⟩ := mem_filter.mp hs
  obtain ⟨hk,hj⟩ := mem_product.mp hb
  obtain ⟨hj1,hj2⟩ := mem_Icc.mp hj
  apply (sample_iff _).mpr
  refine ⟨mem_filter.mpr ⟨mem_product.mpr ⟨hk,mem_Icc.mpr ?_⟩,?_,?_,?_⟩,hl⟩
  · simp only [flipSlope]
    omega
  · simp only [regular, flipSlope, neg_ne_zero,neg_neg]
    exact ⟨hr.1,hr.2.2,hr.2.1⟩
  · simpa [flipSlope] using hg
  · simpa [flipSlope,lengthSq] using And.intro hlo hhi

theorem sample_flipLift {p : Label} (hp : p ∈ sample N) : flipLift p ∈ sample N := by
  obtain ⟨hs,hl⟩ := (sample_iff _).mp hp
  obtain ⟨hb,hr⟩ := mem_filter.mp hl
  obtain ⟨hh,hb⟩ := mem_product.mp hb
  refine (sample_iff _).mpr ⟨hs,mem_filter.mpr ⟨mem_product.mpr ⟨hb,hh⟩,?_⟩⟩
  simpa [lengthSq,flipLift,add_comm] using hr

theorem sample_permute (n : ℕ) (f : Label → ℝ) (e : Label → Label)
    (hee : Function.Involutive e) (he : ∀ p ∈ sample n, e p ∈ sample n) :
    average (sample n) f = average (sample n) (fun p => f (e p)) := by
  unfold average
  rw [sum_permute _ f e he hee.injective.injOn]

theorem flip_pairs (a b c d : Vec N) :
    four (sample N) a b c d = four (sample N) c d a b := by
  unfold four
  rw [sample_permute N _ flipSlope (by intro p; simp [flipSlope]) (fun _ => sample_flipSlope)]
  apply congrArg (average (sample N))
  funext p
  simp only [Label.x,Label.y,Label.u,Label.v,flipSlope,neg_mul,sub_neg_eq_add,← sub_eq_add_neg]
  ring

theorem flip_all (a b c d : Vec N) :
    four (sample N) a b c d = four (sample N) d c b a := by
  unfold four
  rw [sample_permute N _ flipLift (fun _ => rfl) (fun _ => sample_flipLift)]
  apply congrArg (average (sample N))
  funext p
  simp only [Label.x,Label.y,Label.u,Label.v,flipLift]
  ring

def XInverseGoal : Prop :=
  ∀ b : ℝ, 0 < b → b ≤ 1/10^60 → ∀ᶠ n : ℕ in atTop,
    ∀ h a f g : Vec n, Small h → Bounded a 1 → Bounded f 1 → Bounded g 1 →
    (n:ℝ)^(-b) ≤ |four (sample n) h f a g| →
    ∃ p q r : ℝ, (n:ℝ)*(n:ℝ)^(-(10^48*b)) ≤ ⟪h, wave n p q r⟫

theorem inverse_by_symmetry (H : XInverseGoal) : InverseGoal := by
  intro b hb hb'
  filter_upwards [H b hb hb'] with n hn
  intro i h a f g hh ha hf hg he
  cases i <;> simp only [ordered] at he
  · exact hn h a f g hh ha hf hg he
  · rw [flip_pairs] at he
    exact hn h a g f hh ha hg hf he
  · rw [flip_pairs,flip_all] at he
    exact hn h a f g hh ha hf hg he
  · rw [flip_all] at he
    exact hn h a g f hh ha hg hf he

#print axioms flip_pairs
#print axioms flip_all
#print axioms inverse_by_symmetry

/- Two elementary gap lemmas for many small linear phases. -/
theorem near_pair {T D : ℕ} (hd : 0 < D) (ht : 16*D^2 ≤ T)
    {s : Finset ℕ} (hs : s ⊆ range T) (hdens : T ≤ D*s.card) :
    ∃ i ∈ s, ∃ j ∈ s, j < i ∧ i-j ≤ 2*D := by
  have hle : 2*D < T := by nlinarith
  have hh : (range (T+2*D)).card < (s ×ˢ range (2*D)).card := by
    rw [card_product,card_range,card_range]
    nlinarith
  have hmap : Set.MapsTo (fun z : ℕ × ℕ => z.1+z.2)
      ↑(s ×ˢ range (2*D)) ↑(range (T+2*D)) := by
    rintro ⟨i,j⟩ hij
    obtain ⟨hi,hj⟩ := mem_product.mp hij
    exact mem_range.mpr (Nat.add_lt_add (mem_range.mp (hs hi)) (mem_range.mp hj))
  obtain ⟨⟨i,a⟩,hia,⟨j,b⟩,hjb,hne,he⟩ := exists_ne_map_eq_of_card_lt_of_maps_to hh hmap
  obtain ⟨hi,ha⟩ := mem_product.mp hia
  obtain ⟨hj,hb⟩ := mem_product.mp hjb
  have ha' := mem_range.mp ha
  have hb' := mem_range.mp hb
  simp only [ne_eq,Prod.mk.injEq] at hne
  change i+a = j+b at he
  change a < _ at ha'
  change b < _ at hb'
  by_cases hij : j < i
  · exact ⟨i,hi,j,hj,hij,by omega⟩
  · exact ⟨j,hj,i,hi,by omega,by omega⟩

theorem far_pair {T D : ℕ} (hd : 0 < D) (ht : 16*D^2 ≤ T)
    {s : Finset ℕ} (hdens : T ≤ D*s.card)
    (tagOf : ℕ → ℤ) (h : ∀ i ∈ s, tagOf i ∈ side (3*D)) :
    ∃ i ∈ s, ∃ j ∈ s, j < i ∧ tagOf i = tagOf j ∧ T ≤ 16*D^2*(i-j) := by
  let r := T/(8*D^2)
  have hl : 8*D^2*r ≤ T := Nat.mul_div_le _ _
  have hp : 0 < 8*D^2 := by positivity
  have hm := Nat.mod_lt T hp
  have hmod := Nat.mod_add_div T (8*D^2)
  have hr : T ≤ 16*D^2*r := by unfold r; nlinarith
  have hrp : 0 < r := by
    unfold r
    exact Nat.div_pos (by omega) hp
  have hh : (side (3*D) ×ˢ range r).card < s.card := by
    rw [card_product,side_card,card_range]
    apply lt_of_mul_lt_mul_left _ (Nat.zero_le D)
    have h1 : 2*(3*D)+1 < 8*D := by omega
    calc
      _ < D * (8*D*r) := Nat.mul_lt_mul_of_pos_left (Nat.mul_lt_mul_of_pos_right h1 hrp) hd
      _ = 8*D^2*r := by ring
      _ ≤ _ := hl.trans hdens
  let f := fun i : ℕ => (tagOf i,i%r)
  have hmap : Set.MapsTo f ↑s ↑(side (3*D) ×ˢ range r) :=
    fun i hi => mem_product.mpr ⟨h i hi,mem_range.mpr (Nat.mod_lt i hrp)⟩
  have aux (i j : ℕ) (hij : j < i) (he : f i = f j) :
      j < i ∧ tagOf i = tagOf j ∧ T ≤ 16*D^2*(i-j) := by
    have he' : j ≡ i [MOD r] := (congrArg Prod.snd he).symm
    have hdiv := (Nat.modEq_iff_dvd' hij.le).mp he'
    exact ⟨hij,congrArg Prod.fst he,hr.trans
      (Nat.mul_le_mul_left _ (Nat.le_of_dvd (by omega) hdiv))⟩
  obtain ⟨i,hi,j,hj,hne,he⟩ := exists_ne_map_eq_of_card_lt_of_maps_to hh hmap
  rcases lt_or_gt_of_ne hne with hij | hij
  · exact ⟨j,hj,i,hi,aux _ _ hij he.symm⟩
  · exact ⟨i,hi,j,hj,aux _ _ hij he⟩

theorem diff_approx {s : Finset ℕ} {α E : ℝ} {b : ℕ → ℤ}
    (h : ∀ i ∈ s, |(i:ℝ)*α - b i| ≤ E) {i j : ℕ} (hi : i ∈ s) (hj : j ∈ s)
    (hij : j < i) : |((i-j:ℕ):ℝ)*α - ((b i-b j:ℤ):ℝ)| ≤ 2*E := by
  rw [Nat.cast_sub hij.le,Int.cast_sub,show ((i:ℝ)-j)*α-((b i:ℝ)-b j)
    = ((i:ℝ)*α-b i)-((j:ℝ)*α-b j) by ring]
  exact (abs_sub _ _).trans ((add_le_add (h i hi) (h j hj)).trans_eq (two_mul _).symm)

#print axioms near_pair
#print axioms far_pair

/-- A clustered set of large linear correlations forces a precise small denominator. -/
theorem many_linear {T D : ℕ} (hd : 0 < D) (ht : 16*D^2 ≤ T)
    {s : Finset ℕ} (hs : s ⊆ range T) (hdens : T ≤ D*s.card) {α : ℝ}
    {b : ℕ → ℤ} (h : ∀ i ∈ s, |(i:ℝ)*α - b i| ≤ (D:ℝ)/T) :
    ∃ q : ℕ, 0 < q ∧ q ≤ 2*D ∧ ∃ a : ℤ, |(q:ℝ)*α-a| * (T:ℝ)^2 ≤ 64*(D:ℝ)^4 := by
  have ht0 : 0 < T := by nlinarith
  have ht' : 0 < (T:ℝ) := by positivity
  obtain ⟨u,hu,v,hv,hvu,hq⟩ := near_pair hd ht hs hdens
  let q := u-v
  let a := b u-b v
  let E := (q:ℝ)*α-a
  have hq' : (q:ℝ) ≤ 2*D := by exact_mod_cast hq
  have hqt : (q:ℝ) ≤ T := by exact_mod_cast (show q ≤ T by unfold q; nlinarith)
  have he : |E| ≤ 2*((D:ℝ)/T) := diff_approx h hu hv hvu
  let t (i : ℕ) := (q:ℤ)*b i - (i:ℤ)*a
  have htMem (i : ℕ) (hi : i ∈ s) : t i ∈ side (3*D) := by
    have hi' : (i:ℝ) ≤ T := by exact_mod_cast (mem_range.mp (hs hi)).le
    have hh : (t i:ℝ) = (i:ℝ)*E-(q:ℝ)*((i:ℝ)*α-b i) := by
      unfold t E
      push_cast
      ring
    have hle : |(t i:ℝ)| ≤ 3*D := by
      rw [hh]
      apply (abs_sub _ _).trans
      rw [abs_mul,abs_mul, Nat.abs_cast, Nat.abs_cast]
      calc
        _ ≤ T*(2*((D:ℝ)/T)) + T*((D:ℝ)/T) :=
          add_le_add (mul_le_mul hi' he (abs_nonneg _) (by positivity))
            (mul_le_mul hqt (h i hi) (abs_nonneg _) (by positivity))
        _ = _ := by field_simp; ring
    have hle' : |t i| ≤ ((3*D:ℕ):ℤ) := by exact_mod_cast hle
    exact mem_Icc.mpr (abs_le.mp hle')
  obtain ⟨i,hi,j,hj,hij,htag,hgap⟩ := far_pair hd ht hdens t htMem
  have htag' : ((i-j:ℕ):ℝ)*a = (q:ℝ)*((b i-b j:ℤ):ℝ) := by
    have hx := congrArg (fun x : ℤ => (x:ℝ)) htag
    unfold t at hx
    rw [Nat.cast_sub hij.le,Int.cast_sub (b i) (b j)]
    push_cast at hx
    linarith
  have hprod : ((i-j:ℕ):ℝ)*E = (q:ℝ)*(((i-j:ℕ):ℝ)*α - ((b i-b j:ℤ):ℝ)) := by
    unfold E
    rw [mul_sub,mul_sub,htag']
    ring
  have hest : ((i-j:ℕ):ℝ)*|E| * T ≤ 4*(D:ℝ)^2 := by
    rw [← abs_of_nonneg (Nat.cast_nonneg (i-j) : (0:ℝ) ≤ (i-j:ℕ)),← abs_mul,hprod,abs_mul,
      Nat.abs_cast]
    calc
      _ ≤ (2*D)*(2*((D:ℝ)/T))*T := mul_le_mul_of_nonneg_right
        (mul_le_mul hq' (diff_approx h hi hj hij) (abs_nonneg _) (by positivity)) ht'.le
      _ = _ := by field_simp; ring
  refine ⟨q,Nat.sub_pos_of_lt hvu,hq,a,?_⟩
  have hgap' : (T:ℝ) ≤ 16*(D:ℝ)^2*((i-j:ℕ):ℝ) := by exact_mod_cast hgap
  calc
    _ = (T:ℝ)*(|E| * T) := by unfold E; ring
    _ ≤ 16*(D:ℝ)^2*((i-j:ℕ):ℝ)*(|E| * T) :=
      mul_le_mul_of_nonneg_right hgap' (by positivity)
    _ = 16*(D:ℝ)^2*(((i-j:ℕ):ℝ)*|E| * T) := by ring
    _ ≤ 16*(D:ℝ)^2*(4*(D:ℝ)^2) := mul_le_mul_of_nonneg_left hest (by positivity)
    _ = _ := by ring

#print axioms many_linear

def phase (x : ℝ) := Complex.exp ((x:ℂ)*(2*Real.pi*Complex.I))

theorem phase_add (x y : ℝ) : phase (x+y) = phase x * phase y := by
  simp only [phase, Complex.ofReal_add,add_mul,Complex.exp_add]

theorem phase_norm (x : ℝ) : ‖phase x‖ = 1 := by
  simp [phase,Complex.norm_exp]

theorem phase_neg (x : ℝ) : phase (-x) = conj (phase x) := by
  apply mul_left_cancel₀ (a := phase x) (norm_ne_zero_iff.mp (by rw [phase_norm]; norm_num))
  rw [← phase_add,add_neg_cancel,Complex.mul_conj, Complex.normSq_eq_norm_sq,phase_norm]
  simp [phase]

theorem phase_chord (x : ℝ) : 4*|x - round x| ≤ ‖phase x - 1‖ := by
  let y := x - (round x:ℝ)
  have hp : phase x = Complex.exp (Complex.I*((2*Real.pi*y:ℝ):ℂ)) := by
    calc
      _ = phase (y + round x) := by rw [show y + (round x:ℝ) = x by unfold y; ring]
      _ = phase y := by
        rw [phase_add,show phase (round x:ℝ) = 1 by
          unfold phase
          rw [Complex.ofReal_intCast,Complex.exp_int_mul_two_pi_mul_I],mul_one]
      _ = _ := by unfold phase; push_cast; congr 1; ring
  have hr : |Real.pi*y| ≤ Real.pi/2 := by
    rw [abs_mul,abs_of_pos Real.pi_pos]
    exact (mul_le_mul_of_nonneg_left (abs_sub_round x) Real.pi_pos.le).trans_eq (by ring)
  have hs := Real.mul_abs_le_abs_sin hr
  rw [abs_mul,abs_of_pos Real.pi_pos,show 2/Real.pi * (Real.pi * |y|) = 2*|y| by
    field_simp] at hs
  rw [hp, Complex.norm_exp_I_mul_ofReal_sub_one,Real.norm_eq_abs,
    show 2*Real.pi*y/2 = Real.pi*y by ring,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
  change 4*|y| ≤ _
  linarith

theorem linear_cancel (x : ℝ) (L : ℕ) :
    ‖∑ i ∈ range L, phase x ^ i‖ * (4*|x-round x|) ≤ 2 := by
  apply (mul_le_mul_of_nonneg_left (phase_chord x) (norm_nonneg _)).trans
  rw [← norm_mul,geom_sum_mul]
  apply (norm_sub_le _ _).trans
  rw [norm_pow,phase_norm,one_pow,norm_one]
  norm_num

#print axioms linear_cancel

/-- Positive-lag autocorrelation, including the full overlap at lag zero. -/
def corr (f : ℕ → ℂ) (L h : ℕ) :=
  ∑ i ∈ range (L-h), f (i+h) * conj (f i)

theorem triangle_step (f : ℕ → ℂ) (L : ℕ) :
    (∑ h ∈ range (L+1), corr f (L+1) h) =
    (∑ h ∈ range L, corr f L h) + f L * conj (∑ j ∈ range (L+1), f j) := by
  have aux (h : ℕ) (hh : h ∈ range (L+1)) : corr f (L+1) h =
      corr f L h + f L * conj (f (L+1-1-h)) := by
    have hl := mem_range.mp hh
    unfold corr
    rw [show L+1-h = L-h+1 by omega,sum_range_succ,show L-h+h = L by omega,
      Nat.add_sub_cancel]
  rw [sum_congr rfl aux,sum_add_distrib, ← mul_sum,
    sum_range_reflect (fun j => conj (f j)) (L+1),map_sum,sum_range_succ (fun h => corr f L h)]
  simp [corr]

theorem triangle_id {f : ℕ → ℂ} (hf : ∀ j, ‖f j‖ = 1) (L : ℕ) :
    (∑ i ∈ range L, f i) * conj (∑ i ∈ range L, f i) + (L:ℂ) =
    (∑ h ∈ range L, corr f L h) + conj (∑ h ∈ range L, corr f L h) := by
  induction L with
  | zero => simp
  | succ L ih =>
    have hu : f L * conj (f L) = 1 := by
      rw [Complex.mul_conj,Complex.normSq_eq_norm_sq,hf]
      simp
    rw [triangle_step,sum_range_succ]
    simp only [map_add,map_mul,starRingEnd_self_apply,Nat.cast_succ]
    linear_combination ih - hu

theorem triangle_bound {f : ℕ → ℂ} (hf : ∀ j, ‖f j‖ = 1) (L : ℕ) :
    ‖∑ i ∈ range L, f i‖^2 ≤ 2 * ∑ h ∈ range L, ‖corr f L h‖ := by
  have hh := triangle_id hf L
  rw [Complex.mul_conj,Complex.normSq_eq_norm_sq] at hh
  have hre := congrArg Complex.re hh
  simp only [Complex.add_re,Complex.ofReal_re,Complex.natCast_re,Complex.conj_re] at hre
  linarith only [hre, (Complex.re_le_norm _).trans (norm_sum_le (range L) (corr f L)),
    Nat.cast_nonneg L (α:=ℝ)]

def quad (x y c : ℝ) (i : ℕ) := phase (x*i^2+y*i+c)

theorem quad_corr (x y c : ℝ) (L h : ℕ) :
    corr (quad x y c) L h = phase (x*h^2+y*h) *
      ∑ i ∈ range (L-h), (phase ((h:ℝ)*(2*x)))^i := by
  rw [corr,mul_sum]
  refine sum_congr rfl fun i _ => ?_
  have hpow (t : ℝ) : phase t ^ i = phase (i*t) := by
    unfold phase
    rw [← Complex.exp_natCast_mul]
    push_cast
    congr 1
    ring
  rw [quad,quad,← phase_neg,← phase_add,hpow,← phase_add]
  push_cast
  congr 1
  ring

theorem quad_corr_small (x y c : ℝ) (L h : ℕ) :
    ‖corr (quad x y c) L h‖ * (4*|(h:ℝ)*(2*x)-round ((h:ℝ)*(2*x))|) ≤ 2 := by
  rw [quad_corr,norm_mul,phase_norm,one_mul]
  exact linear_cancel _ _

theorem corr_bound {f : ℕ → ℂ} (hf : ∀ i, ‖f i‖ = 1) (L h : ℕ) :
    ‖corr f L h‖ ≤ (L:ℝ) := by
  apply (norm_sum_le _ _).trans
  simp [hf]

#print axioms triangle_bound
#print axioms quad_corr_small

def goodShifts (x : ℝ) (L T D : ℕ) :=
  (range L).filter fun h : ℕ => |(h:ℝ)*(2*x)-round ((h:ℝ)*(2*x))| ≤ (D:ℝ)/T

theorem quadratic_mass {T D L : ℕ} (hT : 0 < T) (hD : 0 < D) (hL : L ≤ T)
    (x y c : ℝ) :
    ‖∑ i ∈ range L, quad x y c i‖^2 ≤
      2*((T:ℝ)*((T:ℝ)/D)+((goodShifts x L T D).card:ℝ)*T) := by
  have ht : 0 < (T:ℝ) := by positivity
  have hd : 0 < (D:ℝ) := by positivity
  have hl : (L:ℝ) ≤ (T:ℝ) := by exact_mod_cast hL
  have hu (i : ℕ) : ‖quad x y c i‖ = 1 := phase_norm _
  apply (triangle_bound hu L).trans
  apply mul_le_mul_of_nonneg_left _ zero_le_two
  let P := fun h : ℕ => |(h:ℝ)*(2*x)-round ((h:ℝ)*(2*x))| ≤ (D:ℝ)/T
  have aux (h : ℕ) (_ : h ∈ range L) :
      ‖corr (quad x y c) L h‖ ≤ (T:ℝ)/D + if P h then (T:ℝ) else 0 := by
    split
    · exact (corr_bound hu L h).trans (hl.trans (le_add_of_nonneg_left (by positivity)))
    · rename_i hn
      have hne : (D:ℝ)/T < |(h:ℝ)*(2*x)-round ((h:ℝ)*(2*x))| := lt_of_not_ge hn
      have he := mul_le_mul_of_nonneg_left hne.le (norm_nonneg (corr (quad x y c) L h))
      have hh : ‖corr (quad x y c) L h‖ * ((D:ℝ)/T) ≤ 1 := by
        linarith only [quad_corr_small x y c L h,he]
      rw [add_zero,le_div_iff₀ hd]
      rwa [← mul_div_assoc,div_le_iff₀ ht, one_mul] at hh
  apply (sum_le_sum aux).trans
  rw [sum_add_distrib,← sum_filter,sum_const,sum_const,card_range,nsmul_eq_mul,nsmul_eq_mul]
  exact add_le_add (mul_le_mul_of_nonneg_right hl (by positivity)) le_rfl

theorem quadratic_inverse_nat {T D L : ℕ} (hD : 0 < D) (ht : 16*D^2 ≤ T) (hL : L ≤ T)
    {x y c : ℝ} (hl : 4*(T:ℝ)^2 ≤ (D:ℝ)*‖∑ i ∈ range L, quad x y c i‖^2) :
    ∃ q : ℕ, 0 < q ∧ q ≤ 4*D ∧ ∃ a : ℤ, |(q:ℝ)*x-a| * (T:ℝ)^2 ≤ 64*(D:ℝ)^4 := by
  let s := goodShifts x L T D
  have hT : 0 < T := by nlinarith
  have hTr : 0 < (T:ℝ) := by positivity
  have hd : 0 < (D:ℝ) := by positivity
  have hs : s ⊆ range T := (filter_subset _ _).trans (range_mono hL)
  have hsum := hl.trans (mul_le_mul_of_nonneg_left (quadratic_mass hT hD hL x y c) hd.le)
  have hden : T ≤ D*s.card := by
    have he : 4*(T:ℝ)^2 ≤ 2*(T:ℝ)^2 + 2*(D:ℝ)*s.card*T := by
      refine hsum.trans (le_of_eq ?_)
      unfold s
      field_simp
    have hle : (T:ℝ) ≤ (D:ℝ)*s.card := by
      apply le_of_mul_le_mul_right _ hTr
      linarith
    exact_mod_cast hle
  obtain ⟨r,hr,hb,a,ha⟩ := many_linear hD ht hs hden (α:=2*x)
    (b := fun i => round ((i:ℝ)*(2*x))) (fun i hi => (mem_filter.mp hi).2)
  refine ⟨2*r,by omega,by omega,a,?_⟩
  rw [show ((2*r:ℕ):ℝ)*x = (r:ℝ)*(2*x) by push_cast; ring]
  exact ha

theorem quadratic_inverse {T L : ℕ} {V : ℝ} (hv : 1 ≤ V) (ht : 400*V^4 ≤ (T:ℝ)) (hL : L ≤ T)
    {x y c : ℝ} (hl : (T:ℝ)/V ≤ ‖∑ i ∈ range L, quad x y c i‖) :
    ∃ q : ℕ, 0 < q ∧ (q:ℝ) ≤ 20*V^2 ∧
      ∃ a : ℤ, |(q:ℝ)*x-a| * (T:ℝ)^2 ≤ 40000*V^8 := by
  let D := ⌈4*V^2⌉₊
  have hp : 0 < V := by linarith
  have hd : 4*V^2 ≤ (D:ℝ) := Nat.le_ceil _
  have hd' : (D:ℝ) ≤ 5*V^2 := by
    unfold D
    nlinarith [Nat.ceil_lt_add_one (show 0 ≤ 4*V^2 by positivity)]
  have hd0 : 0 < D := Nat.ceil_pos.mpr (by positivity)
  have hsize : 16*D^2 ≤ T := by
    have h : 16*(D:ℝ)^2 ≤ (T:ℝ) := by
      nlinarith only [pow_le_pow_left₀ (by positivity) hd' 2,ht]
    exact_mod_cast h
  have hsum : 4*(T:ℝ)^2 ≤ (D:ℝ)*‖∑ i ∈ range L, quad x y c i‖^2 := by
    refine le_trans ?_ (mul_le_mul hd (pow_le_pow_left₀ (by positivity) hl 2)
      (by positivity) (by positivity))
    exact le_of_eq (by field_simp)
  obtain ⟨q,hq,hb,a,ha⟩ := quadratic_inverse_nat hd0 hsize hL hsum
  refine ⟨q,hq,?_,a,ha.trans ?_⟩
  · have h : (q:ℝ) ≤ 4*D := by exact_mod_cast hb
    linarith
  · nlinarith only [pow_le_pow_left₀ (by positivity) hd' 4]

#print axioms quadratic_inverse

/-- A version for arbitrary translated intervals and real ambient length. -/
theorem quadratic_interval {T V : ℝ} {L : ℕ} (hv : 1 ≤ V) (ht : 800*V^4 ≤ T) (hL : (L:ℝ) ≤ T)
    {x y c A : ℝ}
    (hl : T/V ≤ ‖∑ i ∈ range L, phase (x*(A+i)^2+y*(A+i)+c)‖) :
    ∃ q : ℕ, 0 < q ∧ (q:ℝ) ≤ 20*V^2 ∧
      ∃ a : ℤ, |(q:ℝ)*x-a| * T^2 ≤ 160000*V^8 := by
  have hp : 0 < V := by linarith
  have ht0 : 0 < T := lt_of_lt_of_le (by positivity) ht
  have hhalf : T ≤ 2*(⌊T⌋₊:ℝ) := by
    linarith [Nat.lt_floor_add_one T,one_le_pow₀ hv (n:=4)]
  have ht' : 400*V^4 ≤ (⌊T⌋₊:ℝ) := by linarith
  have hq (i : ℕ) : phase (x*(A+i)^2+y*(A+i)+c) =
      quad x (2*x*A+y) (x*A^2+y*A+c) i := by
    unfold quad
    congr 1
    ring
  simp_rw [hq] at hl
  have hh := (div_le_div_of_nonneg_right (Nat.floor_le ht0.le) hp.le).trans hl
  obtain ⟨q,hq,hb,a,ha⟩ := quadratic_inverse hv ht' (Nat.le_floor hL) hh
  refine ⟨q,hq,hb,a,?_⟩
  apply (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ht0.le hhalf 2) (abs_nonneg _)).trans
  linarith only [ha]

#print axioms quadratic_interval

theorem reduce_approx {q : ℕ} (hq : 0 < q) (a : ℤ) (x : ℝ) :
    ∃ m : ℕ, 0 < m ∧ m ≤ q ∧ ∃ b : ℤ, IsCoprime (m:ℤ) b ∧
      |(m:ℝ)*x-b| ≤ |(q:ℝ)*x-a| := by
  have hg : 0 < Int.gcd q a :=
    Nat.pos_of_dvd_of_pos (Int.natCast_dvd_natCast.mp (Int.gcd_dvd_left ..)) hq
  obtain ⟨d,m,b,hd,hcop,hme,hbe⟩ := Int.exists_gcd_one' hg
  have hd' : 0 < (d:ℤ) := by exact_mod_cast hd
  have hmp : 0 < m := by
    by_contra! h
    have hn := mul_nonpos_of_nonpos_of_nonneg h hd'.le
    omega
  have hm : (m.toNat:ℤ) = m := Int.toNat_of_nonneg hmp.le
  refine ⟨m.toNat,by omega,?_,b,by rw [hm]; exact Int.isCoprime_iff_gcd_eq_one.mpr hcop,?_⟩
  · have hx : m ≤ m*(d:ℤ) := le_mul_of_one_le_right hmp.le (by omega)
    omega
  · have hq' : (q:ℝ) = (m.toNat:ℝ)*d := by
      exact_mod_cast (show (q:ℤ) = (m.toNat:ℤ)*(d:ℤ) by rw [hm,hme])
    have ha : (a:ℝ) = (b:ℝ)*d := by exact_mod_cast hbe
    rw [hq',ha,show (m.toNat:ℝ)*d*x-b*d = ((m.toNat:ℝ)*x-b)*d by ring,abs_mul,Nat.abs_cast]
    exact le_mul_of_one_le_right (abs_nonneg _) (by exact_mod_cast hd)

theorem harmonic_grid (L : ℕ) {q : ℕ} (hq : 0 < q) :
    (∑ h ∈ range L, if 0 < h ∧ q ∣ 2*h then ((((2*h)/q:ℕ):ℝ))⁻¹ else 0) ≤
    1 + Real.log ((2*L:ℕ):ℝ) := by
  let s := (range L).filter (fun h : ℕ => 0 < h ∧ q ∣ 2*h)
  let r := fun h : ℕ => 2*h/q
  have he (h : ℕ) (hh : h ∈ s) : r h * q = 2*h :=
    Nat.div_mul_cancel (mem_filter.mp hh).2.2
  have hi : Set.InjOn r ↑s := by
    intro i h1 j h2 hij
    have h := he i h1
    rw [hij,he j h2] at h
    omega
  have hm : s.image r ⊆ Icc 1 (2*L) := by
    intro m hm
    obtain ⟨h,hh,rfl⟩ := mem_image.mp hm
    obtain ⟨hl,hp,hd⟩ := mem_filter.mp hh
    have hl' := mem_range.mp hl
    exact mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd (by omega) hd) hq,
      (Nat.div_le_self _ _).trans (by omega)⟩
  rw [← sum_filter,← sum_image hi (f:=fun j : ℕ => (j:ℝ)⁻¹)]
  have h := harmonic_le_one_add_log (2*L)
  simp only [harmonic_eq_sum_Icc,Rat.cast_sum,Rat.cast_inv,Rat.cast_natCast] at h
  exact (sum_le_sum_of_subset_of_nonneg hm (fun _ _ _ => by positivity)).trans h

theorem refine_lag {q h : ℕ} (hq : 0 < q) (hh : 0 < h) {a b : ℤ}
    (hcop : IsCoprime (q:ℤ) a) {x C : ℝ} (hc : 0 ≤ C)
    (he : (2*h:ℝ)*|(q:ℝ)*x-a| ≤ 1/2)
    (hl : C*(4*|(h:ℝ)*(2*x)-b|) ≤ 2) :
    C*|(q:ℝ)*x-a| ≤ (q:ℝ)*|(q:ℝ)*x-a| +
      if 0 < h ∧ q ∣ 2*h then (((2*h/q:ℕ):ℝ))⁻¹ else 0 := by
  let E := (q:ℝ)*x-a
  let F := (h:ℝ)*(2*x)-b
  let d := (2:ℤ)*h*a-q*b
  have hid : (q:ℝ)*F-2*h*E = (d:ℝ) := by
    unfold F E d
    push_cast
    ring
  change C*(4*|F|) ≤ 2 at hl
  change 2*(h:ℝ)*|E| ≤ 1/2 at he
  change C*|E| ≤ (q:ℝ)*|E| + _
  by_cases hd : d = 0
  · have hmul : ((2*h:ℕ):ℤ)*a = (q:ℤ)*b := by
      push_cast
      exact sub_eq_zero.mp hd
    have hdv : q ∣ 2*h := Int.natCast_dvd_natCast.mp
      (hcop.dvd_of_dvd_mul_right ⟨b,hmul⟩)
    let r := 2*h/q
    have hpp : 0 < r := Nat.div_pos (Nat.le_of_dvd (by omega) hdv) hq
    have hr : (q:ℝ)*r = 2*h := by exact_mod_cast Nat.mul_div_cancel' hdv
    have hf : F = r*E := by
      apply mul_left_cancel₀ (by positivity : (q:ℝ) ≠ 0)
      rw [← mul_assoc,hr]
      rw [hd,Int.cast_zero] at hid
      exact sub_eq_zero.mp hid
    rw [ite_eq_left (And.intro hh hdv)]
    apply le_add_of_nonneg_of_le (by positivity)
    rw [hf,abs_mul,Nat.abs_cast] at hl
    change C * |E| ≤ (r:ℝ)⁻¹
    rw [← one_div, le_div_iff₀ (by positivity)]
    linarith only [hl]
  · have hdpos : 0 < |d| := abs_pos.mpr hd
    have h1 : (1:ℝ) ≤ |(d:ℝ)| := by exact_mod_cast (show 1 ≤ |d| by omega)
    rw [← hid] at h1
    have h2 := h1.trans (abs_sub _ _)
    rw [abs_mul,abs_mul, Nat.abs_cast,abs_of_nonneg (by positivity : 0 ≤ (2:ℝ)*h)] at h2
    have h3 : (1:ℝ)/2 ≤ (q:ℝ)*|F| := by linarith
    have h4 : C ≤ q := by nlinarith only [hl,mul_le_mul_of_nonneg_left h3 hc]
    apply le_add_of_le_of_nonneg (mul_le_mul_of_nonneg_right h4 (abs_nonneg _))
    split <;> positivity

theorem refined_lag_sum {q L : ℕ} (hq : 0 < q) {a : ℤ}
    (hcop : IsCoprime (q:ℤ) a) {x : ℝ} (he : 2*(L:ℝ)*|(q:ℝ)*x-a| ≤ 1/2)
    (y c : ℝ) :
    ‖∑ i ∈ range L, quad x y c i‖^2 * |(q:ℝ)*x-a| ≤
      2*((L:ℝ)*((q:ℝ)+1)*|(q:ℝ)*x-a| + (1 + Real.log ((2*L:ℕ):ℝ))) := by
  let E := |(q:ℝ)*x-a|
  let C := fun h => ‖corr (quad x y c) L h‖
  have hE : 0 ≤ E := by unfold E; positivity
  have hu (i : ℕ) : ‖quad x y c i‖ = 1 := phase_norm _
  have hlag (h : ℕ) (hh : h ∈ range L) :
      C h*E ≤ ((q:ℝ)*E + (if h = 0 then (L:ℝ)*E else 0)) +
        if 0 < h ∧ q ∣ 2*h then (((2*h/q:ℕ):ℝ))⁻¹ else 0 := by
    by_cases hp : h = 0
    · subst h
      simp only [ite_true,lt_self_iff_false,false_and,ite_false,add_zero]
      exact (mul_le_mul_of_nonneg_right (corr_bound hu L 0) hE).trans
        (le_add_of_nonneg_left (by positivity))
    · have hh' : (h:ℝ) ≤ L := by exact_mod_cast (mem_range.mp hh).le
      have he' : (2*h:ℝ)*E ≤ 1/2 :=
        (mul_le_mul_of_nonneg_right (by linarith : 2*(h:ℝ) ≤ 2*L) hE).trans he
      rw [ite_eq_right hp,add_zero]
      exact refine_lag hq (Nat.pos_of_ne_zero hp) hcop (norm_nonneg _)
        he' (quad_corr_small x y c L h)
  have h0 : (∑ h ∈ range L, if h = 0 then (L:ℝ)*E else 0) ≤ (L:ℝ)*E := by
    rw [sum_ite_eq']
    split
    · exact le_rfl
    · positivity
  have hh := sum_le_sum hlag
  rw [sum_add_distrib,sum_add_distrib,sum_const,nsmul_eq_mul,card_range] at hh
  apply (mul_le_mul_of_nonneg_right (triangle_bound hu L) hE).trans
  rw [mul_assoc,sum_mul]
  apply mul_le_mul_of_nonneg_left _ zero_le_two
  refine hh.trans (add_le_add ?_ (harmonic_grid L hq))
  change (L:ℝ)*((q:ℝ)*E) + _ ≤ (L:ℝ)*((q:ℝ)+1)*E
  linarith

#print axioms refined_lag_sum

theorem refine_arith {T V S E L m A : ℝ}
    (hv : 1 ≤ V) (ht : 800*V^4 ≤ T) (hs : T/V ≤ S)
    (hl : 0 ≤ L) (hlt : L ≤ T) (hm : m ≤ 20*V^2) (he : 0 ≤ E) (ha : A ≤ V)
    (h : S^2*E ≤ 2*(L*(m+1)*E + A)) : E*T^2 ≤ 4*V^3 := by
  have hv0 : 0 < V := by linarith
  have ht0 : 0 ≤ T := by linarith [pow_nonneg hv0.le 4]
  have hh : 4*V^2*(m+1) ≤ T := by
    have h1 : m+1 ≤ 21*V^2 := by nlinarith
    have h2 := mul_le_mul_of_nonneg_left h1 (sq_nonneg V)
    nlinarith only [h2,ht,pow_nonneg hv0.le 4]
  have hx : 4*V^2*(m+1)*L ≤ T^2 := by
    rw [sq T]
    exact mul_le_mul hh hlt hl ht0
  have hs' := (div_le_iff₀ hv0).mp hs
  have hs2 := pow_le_pow_left₀ ht0 hs' 2
  linarith only [mul_le_mul_of_nonneg_right hs2 he,
    mul_le_mul_of_nonneg_right h (sq_nonneg V),
    mul_le_mul_of_nonneg_right hx he,mul_le_mul_of_nonneg_left ha (sq_nonneg V)]

/-- The one-variable inverse estimate in B5, with an explicit absolute constant.
The two size conditions on V hold eventually at each of the manuscript's uses. -/
theorem B5 {T V : ℝ} {L : ℕ} (hv : 1000 ≤ V) (ht : V^10 ≤ T)
    (hlog : 1 + Real.log (2*T) ≤ V) (hL : (L:ℝ) ≤ T) {x y c A : ℝ}
    (hl : T/V ≤ ‖∑ i ∈ range L, phase (x*(A+i)^2+y*(A+i)+c)‖) :
    ∃ q : ℕ, 0 < q ∧ (q:ℝ) ≤ 2*V^3 ∧ |(q:ℝ)*x-round ((q:ℝ)*x)| ≤ 4*V^3/T^2 := by
  have hv1 : 1 ≤ V := by linarith
  have hv0 : 0 < V := by linarith
  have ht0 : 0 < T := lt_of_lt_of_le (by positivity) ht
  have hL0 : 0 < L := by
    by_contra! hn
    have he : L = 0 := by omega
    rw [he] at hl
    simp only [range_zero, sum_empty,norm_zero] at hl
    exact (div_pos ht0 hv0).not_ge hl
  have hsize : 640000*V^8 ≤ T := by
    calc
      _ ≤ V^2*V^8 := mul_le_mul_of_nonneg_right (by nlinarith) (by positivity)
      _ = V^10 := by ring
      _ ≤ _ := ht
  have ht' : 800*V^4 ≤ T := by
    linarith [pow_le_pow_right₀ hv1 (show 4 ≤ (8:ℕ) by decide), pow_nonneg hv0.le 4]
  obtain ⟨q,hq,hb,a,ha⟩ := quadratic_interval hv1 ht' hL hl
  obtain ⟨m,hm,hmq,b,hcop,hb'⟩ := reduce_approx hq a x
  have hm' : (m:ℝ) ≤ 20*V^2 := (Nat.cast_le.mpr hmq).trans hb
  have he : 2*(L:ℝ)*|(m:ℝ)*x-b| ≤ 1/2 := by
    have h1 := (mul_le_mul_of_nonneg_right hb' (sq_nonneg T)).trans ha
    have h2 : 2*T*|(m:ℝ)*x-b| ≤ 1/2 := by
      apply le_of_mul_le_mul_right _ ht0
      linarith only [h1,hsize]
    exact (mul_le_mul_of_nonneg_right (by linarith : 2*(L:ℝ) ≤ 2*T) (abs_nonneg _)).trans h2
  have hq' (i : ℕ) : phase (x*(A+i)^2+y*(A+i)+c) =
      quad x (2*x*A+y) (x*A^2+y*A+c) i := by
    unfold quad
    congr 1
    ring
  simp_rw [hq'] at hl
  have htlog : 1 + Real.log ((2*L:ℕ):ℝ) ≤ V := by
    have hlin : ((2*L:ℕ):ℝ) ≤ 2*T := by push_cast; linarith
    linarith [Real.log_le_log (by positivity) hlin]
  refine ⟨m,hm,hm'.trans ?_, (round_le _ b).trans ((le_div_iff₀ (by positivity)).mpr ?_)⟩
  · nlinarith only [mul_le_mul_of_nonneg_right hv (sq_nonneg V), sq_nonneg V]
  · exact refine_arith hv1 ht' hl (by positivity) hL hm' (abs_nonneg _) htlog
      (refined_lag_sum hm hcop he _ _)

#print axioms B5
#check @B5

theorem B5_eventually {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ T : ℝ, ((n:ℝ)^ε)^10 ≤ T → T ≤ 10*n →
    ∀ L : ℕ, (L:ℝ) ≤ T → ∀ x y c A : ℝ,
      T/((n:ℝ)^ε) ≤ ‖∑ i ∈ range L, phase (x*(A+i)^2+y*(A+i)+c)‖ →
      ∃ q : ℕ, 0 < q ∧ (q:ℝ) ≤ 2*((n:ℝ)^ε)^3 ∧
        |(q:ℝ)*x-round ((q:ℝ)*x)| ≤ 4*((n:ℝ)^ε)^3/T^2 := by
  have ht : Tendsto (fun n : ℕ => (n:ℝ)^ε) atTop atTop :=
    (tendsto_rpow_atTop hε).comp tendsto_natCast_atTop_atTop
  have hhalf : 0 < ε/2 := by positivity
  filter_upwards [ht.eventually (eventually_ge_atTop 1000),eventually_ge_atTop 1,
    absorb (1 + (20:ℝ)^(ε/2)/(ε/2)) (show ε/2 < ε by linarith)] with n hv hn h
  intro T hT hT' L hL x y c A hl
  have hn' : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  refine B5 hv hT ?_ hL hl
  have hTpos : 0 < T := lt_of_lt_of_le (by positivity) hT
  calc
    _ ≤ (n:ℝ)^(ε/2) + Real.log (20*n) :=
      add_le_add (Real.one_le_rpow hn' hhalf.le) (Real.log_le_log (by positivity) (by linarith))
    _ ≤ (n:ℝ)^(ε/2) + (20*(n:ℝ))^(ε/2)/(ε/2) :=
      add_le_add le_rfl (Real.log_le_rpow_div (by positivity) hhalf)
    _ = (1 + (20:ℝ)^(ε/2)/(ε/2)) * (n:ℝ)^(ε/2) := by
      rw [Real.mul_rpow (by norm_num) (by positivity)]
      ring
    _ ≤ _ := h

#print axioms B5_eventually

/- Interpolation from a close triple and a widely separated triple. -/
theorem sorted_three {s : Finset ℤ} (h : 2 < s.card) :
    ∃ i ∈ s, ∃ j ∈ s, ∃ k ∈ s, i < j ∧ j < k := by
  have hs : s.Nonempty := card_pos.mp (by omega)
  let i := s.min' hs
  let k := s.max' hs
  have hsub : ¬ s ⊆ {i,k} := fun h' => h.not_ge ((card_le_card h').trans card_le_two)
  obtain ⟨j,hj,hjk⟩ := not_subset.mp hsub
  simp only [mem_insert,mem_singleton,not_or] at hjk
  exact ⟨i,min'_mem _ _,j,hj,k,max'_mem _ _,
    lt_of_le_of_ne (min'_le _ _ hj) (Ne.symm hjk.1),lt_of_le_of_ne (le_max' _ _ hj) hjk.2⟩

theorem mem_side_floor {x : ℤ} {B : ℝ} (hx : |(x:ℝ)| ≤ B) : x ∈ side ⌊B⌋₊ := by
  have h : (x.natAbs:ℝ) ≤ B := by simpa using hx
  have hh := Nat.le_floor h
  exact mem_Icc.mpr ⟨by omega,by omega⟩

theorem near_three {K U : ℝ} (hu : 1 ≤ U) (hk : 1000*U ≤ K)
    {s : Finset ℤ} (hs : ∀ i ∈ s, |(i:ℝ)| ≤ 2*K) (hn : K ≤ 10*U*s.card) :
    ∃ i ∈ s, ∃ j ∈ s, ∃ k ∈ s, i < j ∧ j < k ∧ (k:ℝ)-i ≤ 200*U := by
  let w := ⌊200*U⌋₊
  let a := s ×ˢ range w
  let t := side ⌊3*K⌋₊
  let f := fun z : ℤ × ℕ => z.1+(z.2:ℤ)
  have hw : (w:ℝ) ≤ 200*U := Nat.floor_le (by linarith)
  have hm (z : ℤ × ℕ) (hz : z ∈ a) : f z ∈ t := by
    obtain ⟨hx,hy⟩ := mem_product.mp hz
    apply mem_side_floor
    have hy' : (z.2:ℝ) ≤ w := by exact_mod_cast (mem_range.mp hy).le
    unfold f
    push_cast
    apply (abs_add_le _ _).trans
    rw [Nat.abs_cast]
    linarith [hs _ hx]
  have hc : t.card * 2 < a.card := by
    have ht : (t.card:ℝ) ≤ 6*K+1 := by
      rw [show t = side ⌊3*K⌋₊ from rfl,side_card]
      push_cast
      linarith [Nat.floor_le (by linarith : 0 ≤ 3*K)]
    have hw' : 190*U ≤ (w:ℝ) := by unfold w; linarith [Nat.lt_floor_add_one (200*U)]
    have he : (t.card:ℝ)*2 < (s.card:ℝ)*w := by
      linarith [mul_le_mul_of_nonneg_left hw' (Nat.cast_nonneg s.card : (0:ℝ) ≤ s.card)]
    rw [show a = s ×ˢ range w from rfl,card_product,card_range]
    exact_mod_cast he
  obtain ⟨b,_,hb⟩ := exists_lt_card_fiber_of_mul_lt_card_of_maps_to hm hc
  let u := a.filter fun z => f z = b
  have aux (z : ℤ × ℕ) (hz : z ∈ u) :
      z.1 ∈ s ∧ b-(w:ℤ) ≤ z.1 ∧ z.1 ≤ b := by
    obtain ⟨ha,he⟩ := mem_filter.mp hz
    obtain ⟨hx,hy⟩ := mem_product.mp ha
    have hy' := mem_range.mp hy
    unfold f at he
    exact ⟨hx,by omega,by omega⟩
  have hi : Set.InjOn (Prod.fst : ℤ × ℕ → ℤ) (u : Set (ℤ × ℕ)) := by
    intro a ha c hc he
    have h1 := (mem_filter.mp ha).2
    have h2 := (mem_filter.mp hc).2
    unfold f at h1 h2
    exact Prod.ext he (by omega)
  have hh : 2 < (u.image Prod.fst).card := by rw [card_image_iff.mpr hi]; exact hb
  obtain ⟨i,hi,j,hj,k,hk',hij,hjk⟩ := sorted_three hh
  obtain ⟨p,hp,rfl⟩ := mem_image.mp hi
  obtain ⟨q,hq,rfl⟩ := mem_image.mp hj
  obtain ⟨r,hr,rfl⟩ := mem_image.mp hk'
  refine ⟨_,(aux p hp).1,_,(aux q hq).1,_,(aux r hr).1,hij,hjk,?_⟩
  have hl := (aux p hp).2.1
  have ht := (aux r hr).2.2
  exact le_trans (by exact_mod_cast (show r.1-p.1 ≤ (w:ℤ) by omega) :
    (r.1:ℝ)-p.1 ≤ w) hw

theorem far_three {K U : ℝ} (hu : 1 ≤ U) (hk : 1000*U ≤ K)
    {s : Finset ℤ} (hn : K ≤ 10*U*s.card) :
    ∃ i ∈ s, ∃ j ∈ s, ∃ k ∈ s, i < j ∧ j < k ∧
      K ≤ 50*U*((j:ℝ)-i) ∧ K ≤ 50*U*((k:ℝ)-j) := by
  let w := ⌊K/(40*U)⌋₊
  have hu0 : 0 < U := by linarith
  have hK : 0 < K := by linarith
  have hw : 40*U*w ≤ K := by
    rw [mul_comm]
    exact (le_div_iff₀ (by positivity)).mp (Nat.floor_le (by positivity))
  have hw' : K ≤ 50*U*w := by
    have h := (div_lt_iff₀ (by positivity : 0 < 40*U)).mp (Nat.lt_floor_add_one (K/(40*U)))
    unfold w
    linarith
  have hp : 0 < (w:ℤ) := by
    have h : 0 < (w:ℝ) := pos_of_mul_pos_right (hK.trans_le hw') (by positivity)
    exact_mod_cast h
  let t := Ico (0:ℤ) (w:ℤ)
  have hm (i : ℤ) (_ : i ∈ s) : i % (w:ℤ) ∈ t :=
    mem_Ico.mpr ⟨Int.emod_nonneg _ hp.ne',Int.emod_lt_of_pos _ hp⟩
  have hc : t.card*2 < s.card := by
    have h : (w:ℝ)*2 < (s.card:ℝ) := by
      apply lt_of_mul_lt_mul_left _ hu0.le
      linarith
    simp only [t,Int.card_Ico,sub_zero,Int.toNat_natCast]
    exact_mod_cast h
  obtain ⟨b,_,hb⟩ := exists_lt_card_fiber_of_mul_lt_card_of_maps_to hm hc
  obtain ⟨i,hi,j,hj,k,hk',hij,hjk⟩ := sorted_three hb
  have aux (x y : ℤ) (hxy : x < y) (hx : x % (w:ℤ) = b) (hy : y % (w:ℤ) = b) :
      K ≤ 50*U*((y:ℝ)-x) := by
    have hd : (w:ℤ) ∣ y-x := Int.modEq_iff_dvd.mp (hx.trans hy.symm)
    have hl : (w:ℤ) ≤ y-x := Int.le_of_dvd (by omega) hd
    exact hw'.trans (mul_le_mul_of_nonneg_left (by exact_mod_cast hl) (by positivity))
  exact ⟨i,(mem_filter.mp hi).1,j,(mem_filter.mp hj).1,k,(mem_filter.mp hk').1,hij,hjk,
    aux i j hij (mem_filter.mp hi).2 (mem_filter.mp hj).2,
    aux j k hjk (mem_filter.mp hj).2 (mem_filter.mp hk').2⟩

#print axioms near_three
#print axioms far_three

def NearZ (x e : ℝ) := ∃ a : ℤ, |x-a| ≤ e

def Accurate (x M E : ℝ) := ∃ d : ℤ, 0 < d ∧ (d:ℝ) ≤ M ∧ NearZ (d*x) E

theorem approx_triple {x y c η : ℝ} (hη : 0 ≤ η) {s : Finset ℤ}
    (h : ∀ t ∈ s, NearZ (x*t^2+y*t+c) η) {i j k : ℤ}
    (hi : i ∈ s) (hj : j ∈ s) (hk : k ∈ s) (hij : i < j) (hjk : j < k) :
    ∃ d : ℤ, 0 < d ∧ (d:ℝ) = ((j:ℝ)-i)*(k-j:ℝ)*(k-i:ℝ) ∧
      NearZ (d*x) (3*((k:ℝ)-i)*η) := by
  obtain ⟨a,ha⟩ := h i hi
  obtain ⟨b,hb⟩ := h j hj
  obtain ⟨e,he⟩ := h k hk
  have hab : (0:ℝ) < (j:ℝ)-i := by exact_mod_cast sub_pos.mpr hij
  have hbe : (0:ℝ) < (k:ℝ)-j := by exact_mod_cast sub_pos.mpr hjk
  have hae : (0:ℝ) < (k:ℝ)-i := by linarith
  let d := (j-i)*(k-j)*(k-i)
  have hd : (d:ℝ) = ((j:ℝ)-i)*(k-j:ℝ)*(k-i:ℝ) := by unfold d; push_cast; rfl
  have hd' : 0 < (d:ℝ) := by rw [hd]; positivity
  refine ⟨d,by exact_mod_cast hd',hd,(k-j)*a-(k-i)*b+(j-i)*e,?_⟩
  rw [hd]
  push_cast
  trans |((k:ℝ)-j)*(x*i^2+y*i+c-a) - ((k:ℝ)-i)*(x*j^2+y*j+c-b)
      + ((j:ℝ)-i)*(x*k^2+y*k+c-e)|
  · exact le_of_eq (by congr 1; ring)
  apply (abs_add_le _ _).trans
  apply (add_le_add (abs_sub _ _) le_rfl).trans
  rw [abs_mul,abs_mul,abs_mul,abs_of_pos hab,abs_of_pos hbe,abs_of_pos hae]
  have h1 := mul_le_mul_of_nonneg_left ha hbe.le
  have h2 := mul_le_mul_of_nonneg_left hb hae.le
  have h3 := mul_le_mul_of_nonneg_left he hab.le
  linarith only [h1,h2,h3,mul_nonneg hae.le hη]

theorem rational_agreement {d e : ℤ} {x u v : ℝ} (hd : 0 < (d:ℝ)) (he : 0 < (e:ℝ))
    (h : NearZ (d*x) u) (g : NearZ (e*x) v)
    (hsmall : (e:ℝ)*u + d*v < 1) :
    ∃ a : ℤ, (e:ℝ)*|d*x-a| ≤ (d:ℝ)*v := by
  obtain ⟨a,ha⟩ := h
  obtain ⟨b,hb⟩ := g
  have h1 : |((d*b-e*a:ℤ):ℝ)| < 1 := by
    rw [show ((d*b-e*a:ℤ):ℝ) = (e:ℝ)*(d*x-a) - (d:ℝ)*(e*x-b) by push_cast; ring]
    apply lt_of_le_of_lt (abs_sub _ _)
    rw [abs_mul,abs_mul,abs_of_pos he,abs_of_pos hd]
    exact lt_of_le_of_lt (add_le_add (mul_le_mul_of_nonneg_left ha he.le)
      (mul_le_mul_of_nonneg_left hb hd.le)) hsmall
  have h2 : |d*b-e*a| < (1:ℤ) := by exact_mod_cast h1
  have hh := abs_lt.mp h2
  have h3 : (d:ℝ)*b = (e:ℝ)*a := by exact_mod_cast (show d*b = e*a by omega)
  refine ⟨a,?_⟩
  calc
    _ = |(e:ℝ)*(d*x-a)| := by rw [abs_mul,abs_of_pos he]
    _ = |(d:ℝ)*(e*x-b)| := by rw [mul_sub,mul_sub,← h3,mul_left_comm (e:ℝ)]
    _ ≤ _ := by rw [abs_mul,abs_of_pos hd]; exact mul_le_mul_of_nonneg_left hb hd.le

#print axioms approx_triple
#print axioms rational_agreement

theorem triple_upper {d A B : ℝ} (ha : 0 ≤ A) (hb : 0 ≤ B)
    (he : d = A*B*(A+B)) : d ≤ (A+B)^3 := by
  rw [he, pow_succ (A+B) 2]
  exact mul_le_mul_of_nonneg_right (by nlinarith [sq_nonneg (A-B)]) (by positivity)

theorem interpolation_arith {K U η d e u v : ℝ}
    (hu : 100000000 ≤ U) (hk : 1000*U ≤ K) (hη : 0 ≤ η) (hη' : K^8*η ≤ 1)
    (hd : d ≤ U^4) (he : e ≤ (4*K)^3)
    (hlo : K^3 ≤ (50*U)^3*e) (hu' : 0 ≤ u) (hu'' : u ≤ 12*K*η)
    (hv : 0 ≤ v) (hv' : v ≤ 12*K*η) :
    e*u + d*v < 1 ∧ (∀ W : ℝ, 0 ≤ W → e*W ≤ d*v → W ≤ U^8*η/K^2) := by
  have hu0 : 0 < U := by linarith
  have hK : 1 < K := by linarith
  have hk0 : 0 < K := by linarith
  have hd' : d ≤ K^4 := hd.trans (pow_le_pow_left₀ hu0.le (by linarith) 4)
  constructor
  · have h1 := mul_le_mul he hu'' hu' (by positivity)
    have h2 := mul_le_mul hd' hv' hv (by positivity)
    have h3 : 1000*K^5 ≤ K^8 := by
      rw [show (8:ℕ) = 3+5 by decide,pow_add]
      exact mul_le_mul_of_nonneg_right (by
        linarith [pow_le_pow_right₀ hK.le (show 1 ≤ (3:ℕ) by decide)]) (by positivity)
    have h4 := pow_le_pow_right₀ hK.le (show 4 ≤ (5:ℕ) by decide)
    linarith only [h1,h2,mul_le_mul_of_nonneg_right h3 hη,mul_le_mul_of_nonneg_right h4 hη,hη']
  · intro W hw hh
    rw [le_div_iff₀ (by positivity)]
    apply le_of_mul_le_mul_right _ hk0
    have h1 := mul_le_mul_of_nonneg_right hlo hw
    have h2 := mul_le_mul_of_nonneg_left (hh.trans
        (mul_le_mul hd hv' hv (by positivity))) (show 0 ≤ (50*U)^3 by positivity)
    have h3 := mul_le_mul_of_nonneg_right (by linarith : (1500000:ℝ) ≤ U)
      (by positivity : 0 ≤ U^7*η*K)
    linarith only [h1,h2,h3]

set_option maxHeartbeats 800000 in
theorem interpolate {K U η x y c : ℝ} (hu : 100000000 ≤ U) (hk : 1000*U ≤ K)
    (hη : 0 ≤ η) (hη' : K^8*η ≤ 1)
    {s : Finset ℤ} (hs : ∀ i ∈ s, |(i:ℝ)| ≤ 2*K) (hn : K ≤ 10*U*s.card)
    (h : ∀ t ∈ s, NearZ (x*t^2+y*t+c) η) : Accurate x (U^4) (U^8*η/K^2) := by
  have hu1 : 1 ≤ U := by linarith
  have hu0 : 0 < U := by linarith
  have hK : 0 < K := by linarith
  obtain ⟨i,hi,j,hj,k,hk',hij,hjk,hsmall⟩ := near_three hu1 hk hs hn
  obtain ⟨a,ha,b,hb,r,hr,hab,hbr,h1,h2⟩ := far_three hu1 hk hn
  obtain ⟨d,hd,hde,hdv⟩ := approx_triple hη h hi hj hk' hij hjk
  obtain ⟨e,he,hee,hev⟩ := approx_triple hη h ha hb hr hab hbr
  have hij' : (i:ℝ) < j := by exact_mod_cast hij
  have hjk' : (j:ℝ) < k := by exact_mod_cast hjk
  have hab' : (a:ℝ) < b := by exact_mod_cast hab
  have hbr' : (b:ℝ) < r := by exact_mod_cast hbr
  have hd' : 0 < (d:ℝ) := by exact_mod_cast hd
  have he' : 0 < (e:ℝ) := by exact_mod_cast he
  have hdu : (d:ℝ) ≤ U^4 := by
    calc
      _ ≤ ((j:ℝ)-i+(k-j:ℝ))^3 := triple_upper (by linarith) (by linarith)
          (by rw [hde]; ring)
      _ ≤ (200*U)^3 := pow_le_pow_left₀ (by linarith) (by linarith) _
      _ ≤ _ := by
        have aux : (8000000:ℝ) ≤ U := by linarith
        linarith only [mul_le_mul_of_nonneg_right aux (by positivity : 0 ≤ U^3)]
  have hspan : (r:ℝ)-a ≤ 4*K := by
    linarith [(abs_le.mp (hs _ hr)).2,(abs_le.mp (hs _ ha)).1]
  have heu : (e:ℝ) ≤ (4*K)^3 := by
    calc
      _ ≤ ((b:ℝ)-a+(r-b:ℝ))^3 := triple_upper (by linarith) (by linarith)
          (by rw [hee]; ring)
      _ ≤ _ := pow_le_pow_left₀ (by linarith) (by linarith) _
  have hel : K^3 ≤ (50*U)^3*(e:ℝ) := by
    have h3 : K ≤ 50*U*((r:ℝ)-a) := by nlinarith
    have hm := mul_le_mul (mul_le_mul h1 h2 hK.le (hK.le.trans h1)) h3 hK.le
      (mul_nonneg (hK.le.trans h1) (hK.le.trans h2))
    rw [hee]
    linarith only [hm]
  have hu' : 0 ≤ 3*((k:ℝ)-i)*η := mul_nonneg (by linarith) hη
  have hv' : 0 ≤ 3*((r:ℝ)-a)*η := mul_nonneg (by linarith) hη
  obtain ⟨hg,hw⟩ := interpolation_arith hu hk hη hη' hdu heu hel hu'
    (mul_le_mul_of_nonneg_right (by linarith) hη) hv' (mul_le_mul_of_nonneg_right
      (by linarith) hη)
  obtain ⟨m,hm⟩ := rational_agreement hd' he' hdv hev hg
  exact ⟨d,hd,hdu,m,hw _ (abs_nonneg _) hm⟩

#print axioms interpolate

def DenseBox (s : Finset Pair) (K U : ℝ) : Prop :=
  K^2 ≤ U*s.card ∧ ∀ z ∈ s, |(z.1:ℝ)| ≤ 2*K ∧ |(z.2:ℝ)| ≤ 2*K

theorem dense_line {s : Finset Pair} {K U : ℝ}
    (hu : 1 ≤ U) (hk : 1000*U ≤ K) (hs : DenseBox s K U)
    (t l : Pair → ℤ) (ht : ∀ z ∈ s, |(t z:ℝ)| ≤ 2*K) (hl : ∀ z ∈ s, |(l z:ℝ)| ≤ 4*K)
    (hinj : ∀ a b : Pair, t a = t b → l a = l b → a = b) :
    ∃ b : ℤ, ∃ r : Finset ℤ, (∀ i ∈ r, |(i:ℝ)| ≤ 2*K) ∧ K ≤ 10*U*r.card ∧
      ∀ i ∈ r, ∃ z ∈ s, t z = i ∧ l z = b := by
  let w := side ⌊4*K⌋₊
  have hK : 1 ≤ K := by linarith
  have hmap : Set.MapsTo l ↑s ↑w := fun z hz => mem_side_floor (hl z hz)
  have hc : (w.card:ℝ) ≤ 9*K := by
    unfold w
    rw [side_card]
    push_cast
    linarith [Nat.floor_le (by linarith : 0 ≤ 4*K)]
  let v := fun b : ℤ => s.filter (fun z => l z = b)
  have hex : ∃ b ∈ w, K ≤ 10*U*(v b).card := by
    by_contra! h
    have hh := sum_le_sum (s:=w) (fun b hb => (h b hb).le)
    unfold v at hh
    rw [← mul_sum,← Nat.cast_sum,← card_eq_sum_card_fiberwise hmap,sum_const,nsmul_eq_mul] at hh
    have hp : 0 < K := by linarith
    linarith only [hs.1,hh,mul_le_mul_of_nonneg_right hc hp.le,sq_pos_of_pos hp]
  obtain ⟨b,_,hb⟩ := hex
  have hin : Set.InjOn t ↑(v b) := by
    intro z hz y hy he
    exact hinj z y he ((mem_filter.mp hz).2.trans (mem_filter.mp hy).2.symm)
  refine ⟨b,(v b).image t,?_,by rw [card_image_iff.mpr hin]; exact hb,?_⟩
  · intro i hi
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hi
    exact ht z (mem_filter.mp hz).1
  · intro i hi
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hi
    exact ⟨z,(mem_filter.mp hz).1,rfl,(mem_filter.mp hz).2⟩

theorem Accurate.mono {x M E M' E' : ℝ} (h : Accurate x M E)
    (hm : M ≤ M') (he : E ≤ E') : Accurate x M' E' := by
  obtain ⟨d,hd,hb,a,ha⟩ := h
  exact ⟨d,hd,hb.trans hm,a,ha.trans he⟩

theorem Accurate.sub {x y M N E F : ℝ} (hx : Accurate x M E) (hy : Accurate y N F) :
    Accurate (x-y) (M*N) (N*E+M*F) := by
  obtain ⟨d,hd,hb,a,ha⟩ := hx
  obtain ⟨e,he,hc,b,hg⟩ := hy
  have hd' : 0 < (d:ℝ) := by exact_mod_cast hd
  have he' : 0 < (e:ℝ) := by exact_mod_cast he
  refine ⟨d*e,mul_pos hd he,?_,e*a-d*b,?_⟩
  · rw [Int.cast_mul]
    exact mul_le_mul hb hc he'.le (hd'.le.trans hb)
  · rw [show ((d*e:ℤ):ℝ)*(x-y)-((e*a-d*b:ℤ):ℝ) =
        (e:ℝ)*(d*x-a)-(d:ℝ)*(e*y-b) by push_cast; ring]
    apply (abs_sub _ _).trans
    rw [abs_mul,abs_mul,abs_of_pos he',abs_of_pos hd']
    exact add_le_add (mul_le_mul hc ha (abs_nonneg _) (he'.le.trans hc))
      (mul_le_mul hb hg (abs_nonneg _) (hd'.le.trans hb))

theorem three_directions {s : Finset Pair} {K U η a b c : ℝ}
    (hu : 100000000 ≤ U) (hk : 1000*U ≤ K) (hη : 0 ≤ η) (hη' : K^8*η ≤ 1)
    (hs : DenseBox s K U)
    (h : ∀ z ∈ s, NearZ (a*z.1^2+b*z.1*z.2+c*z.2^2) η) :
    Accurate a (U^4) (U^8*η/K^2) ∧ Accurate c (U^4) (U^8*η/K^2) ∧
    Accurate (a+b+c) (U^4) (U^8*η/K^2) := by
  have hu' : 1 ≤ U := by linarith
  have hx (z : Pair) (hz : z ∈ s) := (hs.2 z hz).1
  have hy (z : Pair) (hz : z ∈ s) := (hs.2 z hz).2
  constructor
  · obtain ⟨d,r,hr,hc,he⟩ := dense_line hu' hk hs Prod.fst Prod.snd hx
      (fun z hz => by linarith [hy z hz]) (fun _ _ => Prod.ext)
    apply interpolate hu hk hη hη' hr hc (y := b*d) (c := c*d^2)
    intro t ht
    obtain ⟨z,hz,ht',hd'⟩ := he t ht
    rw [← ht',← hd']
    convert h z hz using 1
    ring
  constructor
  · obtain ⟨d,r,hr,hc,he⟩ := dense_line hu' hk hs Prod.snd Prod.fst hy
      (fun z hz => by linarith [hx z hz]) (fun _ _ h1 h2 => Prod.ext h2 h1)
    apply interpolate hu hk hη hη' hr hc (y := b*d) (c := a*d^2)
    intro t ht
    obtain ⟨z,hz,ht',hd'⟩ := he t ht
    rw [← ht',← hd']
    convert h z hz using 1
    ring
  · have hline (z : Pair) (hz : z ∈ s) : |((z.2-z.1:ℤ):ℝ)| ≤ 4*K := by
      rw [Int.cast_sub]
      exact (abs_sub _ _).trans (by linarith [hx z hz,hy z hz])
    obtain ⟨d,r,hr,hc,he⟩ := dense_line hu' hk hs Prod.fst (fun z => z.2-z.1) hx
      hline (fun _ _ h1 h2 => Prod.ext h1 (by omega))
    apply interpolate hu hk hη hη' hr hc (y := (b+2*c)*d) (c := c*d^2)
    intro t ht
    obtain ⟨z,hz,ht',hd'⟩ := he t ht
    rw [← ht',← hd',Int.cast_sub]
    convert h z hz using 1
    ring

theorem B6_quadratic {s : Finset Pair} {K U η a b c : ℝ}
    (hu : 100000000 ≤ U) (hk : 1000*U ≤ K) (hη : 0 ≤ η) (hη' : K^10*η ≤ 1)
    (hs : DenseBox s K U)
    (h : ∀ z ∈ s, NearZ (a*z.1^2+b*z.1*z.2+c*z.2^2) η) :
    Accurate a (U^40) (U^40*η/K^2) ∧ Accurate b (U^40) (U^40*η/K^2) ∧
    Accurate c (U^40) (U^40*η/K^2) := by
  have h1 : 1 ≤ K := by linarith
  have h2 : 1 ≤ U := by linarith
  have hη8 := (mul_le_mul_of_nonneg_right
    (pow_le_pow_right₀ h1 (by decide : 8 ≤ (10:ℕ))) hη).trans hη'
  obtain ⟨ha,hc,hd⟩ := three_directions hu hk hη hη8 hs h
  have hb := (hd.sub ha).sub hc
  rw [show a+b+c-a-c = b by ring] at hb
  have hm := pow_le_pow_right₀ h2 (by decide : 4 ≤ (40:ℕ))
  have he := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
    (pow_le_pow_right₀ h2 (by decide : 8 ≤ (40:ℕ))) hη) (sq_nonneg K)
  refine ⟨ha.mono hm he,hb.mono ?_ ?_,hc.mono hm he⟩
  · rw [← pow_add,← pow_add]
    exact pow_le_pow_right₀ h2 (by decide)
  · have hpow : 3*U^16 ≤ U^40 := by
      have hU : 0 < U := by linarith
      calc
        _ ≤ U*U^16 := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
        _ = U^17 := by ring
        _ ≤ _ := pow_le_pow_right₀ h2 (by decide)
    calc
      _ = 3*U^16*η/K^2 := by ring
      _ ≤ _ := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hpow hη) (sq_nonneg K)

#print axioms three_directions
#print axioms B6_quadratic

theorem B6_linear {s : Finset Pair} {K U η a b : ℝ}
    (hu : 100000000 ≤ U) (hk : 1000*U ≤ K) (hη : 0 ≤ η) (hη' : K^10*η ≤ 1)
    (hs : DenseBox s K U) (h : ∀ z ∈ s, NearZ (a*z.1+b*z.2) η) :
    Accurate a (U^40) (U^40*η/K) ∧ Accurate b (U^40) (U^40*η/K) := by
  have h1 : 2 ≤ K := by linarith
  have h2 : 1 ≤ U := by linarith
  have hk0 : 0 < K := by linarith
  have hu0 : 0 < U := by linarith
  have he : K^8*(2*K*η) ≤ 1 := by
    have hm := mul_le_mul_of_nonneg_right h1 (by positivity : 0 ≤ K^9*η)
    linarith only [hm,hη']
  have aux (z : Pair) (hz : z ∈ s) (t : ℤ) (ht : |(t:ℝ)| ≤ 2*K) :
      NearZ ((t:ℝ)*(a*z.1+b*z.2)) (2*K*η) := by
    obtain ⟨j,hj⟩ := h _ hz
    refine ⟨t*j,?_⟩
    rw [Int.cast_mul,← mul_sub,abs_mul]
    exact mul_le_mul ht hj (abs_nonneg _) (by positivity)
  have hx (z : Pair) (hz : z ∈ s) :
      NearZ (a*z.1^2+b*z.1*z.2+(0:ℝ)*z.2^2) (2*K*η) := by
    convert aux z hz z.1 (hs.2 z hz).1 using 1
    ring
  have hy (z : Pair) (hz : z ∈ s) :
      NearZ ((0:ℝ)*z.1^2+a*z.1*z.2+b*z.2^2) (2*K*η) := by
    convert aux z hz z.2 (hs.2 z hz).2 using 1
    ring
  have hx' := (three_directions hu hk (by positivity) he hs hx).1
  have hy' := (three_directions hu hk (by positivity) he hs hy).2.1
  have hm := pow_le_pow_right₀ h2 (by decide : 4 ≤ (40:ℕ))
  have hE : U^8*(2*K*η)/K^2 ≤ U^40*η/K := by
    have hp : 2*U^8 ≤ U^40 := by
      calc
        _ ≤ U*U^8 := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
        _ = U^9 := by ring
        _ ≤ _ := pow_le_pow_right₀ h2 (by decide)
    rw [show U^8*(2*K*η)/K^2 = 2*U^8*η/K by field_simp]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hp hη) hk0.le
  exact ⟨hx'.mono hm hE,hy'.mono hm hE⟩

#print axioms B6_linear
#check @B6_linear
#check @B6_quadratic

/- The linear terms on a line can be detected by shifting by the full common denominator. -/
theorem phase_lift {x : ℝ} {E : ℝ} (h : NearZ x E) : ‖phase x - 1‖ ≤ 8*E := by
  obtain ⟨a,ha⟩ := h
  have hp : phase x = Complex.exp (Complex.I*((2*Real.pi*(x-a):ℝ):ℂ)) := by
    calc
      _ = phase ((x-a)+a) := by rw [sub_add_cancel]
      _ = phase (x-a) := by
        rw [phase_add,show phase (a:ℝ) = 1 by
          unfold phase
          rw [Complex.ofReal_intCast,Complex.exp_int_mul_two_pi_mul_I],mul_one]
      _ = _ := by unfold phase; push_cast; congr 1; ring
  rw [hp]
  apply Real.norm_exp_I_mul_ofReal_sub_one_le.trans
  rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (by positivity : 0 ≤ 2*Real.pi)]
  exact mul_le_mul (by linarith [Real.pi_le_four]) ha (abs_nonneg _) (by norm_num)

theorem phase_diff {x y E : ℝ} (he : NearZ (x-y) E) :
    ‖phase x-phase y‖ ≤ 8*E := by
  have hh : phase x-phase y = (phase (x-y)-1)*phase y := by
    rw [sub_mul,← phase_add,sub_add_cancel,one_mul]
  rw [hh,norm_mul,phase_norm,mul_one]
  exact phase_lift he

theorem shift_loss {f : ℕ → ℂ} (hf : ∀ i, ‖f i‖ = 1) (L q : ℕ) :
    ‖(∑ i ∈ range L, f (q+i)) - ∑ i ∈ range L, f i‖ ≤ 2*(q:ℝ) := by
  have he : (∑ i ∈ range L, f (q+i)) - ∑ i ∈ range L, f i =
      (∑ i ∈ range q, f (L+i)) - ∑ i ∈ range q, f i := by
    have hh : (∑ i ∈ range (q+L), f i) = ∑ i ∈ range (L+q), f i := by rw [add_comm q]
    rw [sum_range_add,sum_range_add] at hh
    linear_combination hh
  rw [he]
  apply (norm_sub_le _ _).trans
  apply (add_le_add (norm_sum_le _ _) (norm_sum_le _ _)).trans
  simp [hf,two_mul]

theorem phase_shift (F : ℕ → ℝ) {L q : ℕ} {y E : ℝ}
    (h : ∀ i ∈ range L, NearZ (F (q+i) - (y+F i)) E) :
    ‖∑ i ∈ range L, phase (F i)‖ * (4*|y-round y|) ≤ 2*(q:ℝ)+L*(8*E) := by
  let f (i : ℕ) := phase (F i)
  let A := ∑ i ∈ range L, f i
  let B := ∑ i ∈ range L, f (q+i)
  have hh : ‖B-phase y*A‖ ≤ (L:ℝ)*(8*E) := by
    unfold B A
    rw [mul_sum,← sum_sub_distrib]
    apply (norm_sum_le _ _).trans
    apply (sum_le_card_nsmul _ _ (8*E) ?_).trans (by rw [card_range,nsmul_eq_mul])
    intro i hi
    unfold f
    rw [← phase_add]
    exact phase_diff (h i hi)
  have ha : ‖B-A‖ ≤ 2*(q:ℝ) := shift_loss (f:=f) (fun _ => phase_norm _) L q
  apply (mul_le_mul_of_nonneg_left (phase_chord y) (norm_nonneg A)).trans
  rw [mul_comm,← norm_mul,sub_mul,one_mul]
  have he : phase y*A-A = (B-A)-(B-phase y*A) := by ring
  rw [he]
  exact (norm_sub_le _ _).trans (add_le_add ha hh)

#print axioms phase_shift

def linePhase (A : ℤ) (x y c : ℝ) (i : ℕ) := x*((A:ℝ)+i)^2+y*((A:ℝ)+i)+c

def LargeLine (H R x y : ℝ) : Prop :=
  ∃ (A : ℤ) (L : ℕ) (c : ℝ), (L:ℝ) ≤ 4*H ∧
    (∀ i ∈ range L, |(A:ℝ)+i| ≤ H) ∧
    4*H/(R^3) ≤ ‖∑ i ∈ range L, phase (linePhase A x y c i)‖

theorem line_shift_error {H x y z c E : ℝ} {A m : ℤ} {i q : ℕ}
    (hi : |(A:ℝ)+i| ≤ H) (hm : |(m:ℝ)| ≤ H) (hq : (q:ℝ) ≤ H)
    (hx : NearZ ((q:ℝ)*x) E) (hz : NearZ ((q:ℝ)*z) E) :
    NearZ (linePhase A x (y+m*z) c (q+i) - ((q:ℝ)*y + linePhase A x (y+m*z) c i))
      (4*H*E) := by
  obtain ⟨a,ha⟩ := hx
  obtain ⟨b,hb⟩ := hz
  let r : ℤ := 2*(A+i)+q
  have hr : |(r:ℝ)| ≤ 3*H := by
    unfold r
    push_cast
    apply (abs_add_le _ _).trans
    rw [abs_mul,abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2), Nat.abs_cast]
    linarith
  refine ⟨r*a+m*b,?_⟩
  trans |(r:ℝ)*((q:ℝ)*x-a) + (m:ℝ)*((q:ℝ)*z-b)|
  · exact le_of_eq (by unfold linePhase r; push_cast; congr 1; ring)
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_mul]
  calc
    _ ≤ 3*H*E+H*E := add_le_add (mul_le_mul hr ha (abs_nonneg _) ((abs_nonneg _).trans hr))
      (mul_le_mul hm hb (abs_nonneg _) ((abs_nonneg _).trans hm))
    _ = _ := by ring

theorem line_linear {H R x y z : ℝ} {m : ℤ} {q : ℕ} (hr : 10 ≤ R) (hh : R^30 ≤ H)
    (hm : |(m:ℝ)| ≤ H) (hq : (q:ℝ) ≤ R^30)
    (hx : NearZ ((q:ℝ)*x) (R^32/H^2)) (hz : NearZ ((q:ℝ)*z) (R^32/H^2))
    (hl : LargeLine H R x (y+m*z)) : NearZ ((q:ℝ)*y) (R^70/H) := by
  have hr0 : 0 < R := by linarith
  have hr1 : 1 ≤ R := by linarith
  have hH : 0 < H := lt_of_lt_of_le (by positivity) hh
  obtain ⟨A,L,c,hL,hs,hg⟩ := hl
  have he := phase_shift (linePhase A x (y+m*z) c) (L:=L) (q:=q) (y:=(q:ℝ)*y)
    (fun i hi => line_shift_error (hs i hi) hm (hq.trans hh) hx hz)
  refine ⟨round ((q:ℝ)*y),?_⟩
  apply le_of_mul_le_mul_left _ (show 0 < 4*H/R^3*4 by positivity)
  rw [mul_assoc (4*H/R^3)]
  apply (mul_le_mul_of_nonneg_right hg (by positivity)).trans
  apply he.trans
  apply (add_le_add (mul_le_mul_of_nonneg_left hq zero_le_two)
    (mul_le_mul_of_nonneg_right hL (by positivity))).trans
  have h30 := pow_le_pow_right₀ hr1 (by decide : 30 ≤ (32:ℕ))
  have h67 : 10*R^32 ≤ R^67 := by
    calc
      _ ≤ R*R^32 := mul_le_mul_of_nonneg_right hr (by positivity)
      _ = R^33 := by ring
      _ ≤ _ := pow_le_pow_right₀ hr1 (by decide)
  rw [show 4*H*(8*(4*H*(R^32/H^2))) = 128*R^32 by field_simp; ring,
    show 4*H/R^3*4*(R^70/H) = 16*R^67 by field_simp; ring]
  linarith only [h30,h67,pow_nonneg hr0.le 32]

#print axioms line_linear

theorem NearZ.mono {x E E' : ℝ} (h : NearZ x E) (hle : E ≤ E') : NearZ x E' := by
  obtain ⟨a,ha⟩ := h
  exact ⟨a,ha.trans hle⟩

theorem NearZ.scale {x E B : ℝ} (h : NearZ x E) {m : ℕ} (hm : (m:ℝ) ≤ B) :
    NearZ ((m:ℝ)*x) (B*E) := by
  obtain ⟨a,ha⟩ := h
  refine ⟨m*a,?_⟩
  rw [Int.cast_mul,Int.cast_natCast,← mul_sub,abs_mul,Nat.abs_cast]
  exact mul_le_mul hm ha (abs_nonneg _) ((Nat.cast_nonneg _).trans hm)

theorem NearZ.sub {x y E F : ℝ} (hx : NearZ x E) (hy : NearZ y F) :
    NearZ (x-y) (E+F) := by
  obtain ⟨a,ha⟩ := hx
  obtain ⟨b,hb⟩ := hy
  refine ⟨a-b,?_⟩
  rw [Int.cast_sub,show x-y-((a:ℝ)-b) = (x-a)-(y-b) by ring]
  exact (abs_sub _ _).trans (add_le_add ha hb)

theorem line_quadratic {H R x y : ℝ} (hr : 10 ≤ R) (hh : R^30 ≤ H)
    (hlog : 1 + Real.log (8*H) ≤ R^3) (hl : LargeLine H R x y) :
    ∃ q : ℕ, 0 < q ∧ (q:ℝ) ≤ 2*R^9 ∧ NearZ ((q:ℝ)*x) (R^9/H^2) := by
  obtain ⟨A,L,c,hL,_,hg⟩ := hl
  have hr0 : 0 < R := by linarith
  have hH : 0 < H := lt_of_lt_of_le (by positivity) hh
  have hv : 1000 ≤ R^3 := by
    exact le_trans (by norm_num : (1000:ℝ) ≤ 10^3) (pow_le_pow_left₀ (by positivity) hr 3)
  have ht : (R^3)^10 ≤ 4*H := by rw [← pow_mul,show (3:ℕ)*10 = 30 by decide]; linarith
  rw [show 8*H = 2*(4*H) by ring] at hlog
  unfold linePhase at hg
  obtain ⟨q,hq,hb,he⟩ := B5 hv ht hlog hL hg
  rw [← pow_mul,show (3:ℕ)*3 = 9 by decide] at hb he
  refine ⟨q,hq,hb,_,he.trans ?_⟩
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith only [show 0 ≤ R^9*H^2 by positivity]

def ThreeLines (H R a b c x y : ℝ) : Prop :=
  (∃ m : ℤ, |(m:ℝ)| ≤ H ∧ LargeLine H R a (x+m*b)) ∧
  (∃ m : ℤ, |(m:ℝ)| ≤ H ∧ LargeLine H R c (y+m*b)) ∧
  ∃ t : ℝ, LargeLine H R (a+b+c) t

def JointApprox (H R a b c x y : ℝ) (q : ℕ) : Prop :=
  NearZ ((q:ℝ)*a) (R^70/H^2) ∧ NearZ ((q:ℝ)*b) (R^70/H^2) ∧
  NearZ ((q:ℝ)*c) (R^70/H^2) ∧ NearZ ((q:ℝ)*x) (R^70/H) ∧ NearZ ((q:ℝ)*y) (R^70/H)

theorem joint_quadratic {H R a b c : ℝ} {p q r : ℕ} (hr : 10 ≤ R)
    (hp : (p:ℝ) ≤ 2*R^9) (hq : (q:ℝ) ≤ 2*R^9) (hw : (r:ℝ) ≤ 2*R^9)
    (ha : NearZ ((p:ℝ)*a) (R^9/H^2)) (hc : NearZ ((q:ℝ)*c) (R^9/H^2))
    (hb : NearZ ((r:ℝ)*(a+b+c)) (R^9/H^2)) :
    ((p*q*r:ℕ):ℝ) ≤ R^30 ∧ NearZ (((p*q*r:ℕ):ℝ)*a) (R^32/H^2) ∧
    NearZ (((p*q*r:ℕ):ℝ)*b) (R^32/H^2) ∧ NearZ (((p*q*r:ℕ):ℝ)*c) (R^32/H^2) := by
  have hr0 : 0 < R := by linarith
  have h3 : 1000 ≤ R^3 := le_trans (by norm_num : (1000:ℝ) ≤ 10^3)
    (pow_le_pow_left₀ (by positivity) hr 3)
  have hh {i j : ℕ} (hi : (i:ℝ) ≤ 2*R^9) (hj : (j:ℝ) ≤ 2*R^9) :
      ((i*j:ℕ):ℝ) ≤ (2*R^9)*(2*R^9) := by
    rw [Nat.cast_mul]
    exact mul_le_mul hi hj (by positivity) (by positivity)
  constructor
  · rw [Nat.cast_mul]
    apply (mul_le_mul (hh hp hq) hw (by positivity) (by positivity)).trans
    linarith only [mul_le_mul_of_nonneg_right h3 (pow_nonneg hr0.le 27),pow_nonneg hr0.le 27]
  let E := 2*R^9*(2*R^9)*(R^9/H^2)
  have h1 : NearZ (((p*q*r:ℕ):ℝ)*a) E := by
    convert ha.scale (hh hq hw) using 1
    push_cast
    ring
  have h2 : NearZ (((p*q*r:ℕ):ℝ)*c) E := by
    convert hc.scale (hh hp hw) using 1
    push_cast
    ring
  have h4 : NearZ (((p*q*r:ℕ):ℝ)*b) (E+E+E) := by
    convert ((hb.scale (hh hp hq)).sub h1).sub h2 using 1
    push_cast
    ring
  have hE : E+E+E ≤ R^32/H^2 := by
    have h5 : 12 ≤ R^5 := le_trans (by norm_num : (12:ℝ) ≤ 10^5)
      (pow_le_pow_left₀ (by positivity) hr 5)
    unfold E
    calc
      _ = 12*R^27/H^2 := by ring
      _ ≤ _ := div_le_div_of_nonneg_right
        (by linarith only [mul_le_mul_of_nonneg_right h5 (pow_nonneg hr0.le 27)]) (sq_nonneg _)
  have h0 : 0 ≤ E := by unfold E; positivity
  exact ⟨h1.mono (by linarith),h4.mono hE,h2.mono (by linarith)⟩

theorem joint_approx {H R a b c x y : ℝ} (hr : 10 ≤ R) (hh : R^30 ≤ H)
    (hlog : 1 + Real.log (8*H) ≤ R^3) (hl : ThreeLines H R a b c x y) :
    ∃ q : ℕ, 0 < q ∧ (q:ℝ) ≤ R^30 ∧ JointApprox H R a b c x y q := by
  obtain ⟨⟨m,hm,hx⟩,⟨n,hn,hy⟩,t,ht⟩ := hl
  obtain ⟨p,hp,hp',ha⟩ := line_quadratic hr hh hlog hx
  obtain ⟨q,hq,hq',hc⟩ := line_quadratic hr hh hlog hy
  obtain ⟨r,hw,hw',hb⟩ := line_quadratic hr hh hlog ht
  obtain ⟨hu,h1,h2,h3⟩ := joint_quadratic hr hp' hq' hw' ha hc hb
  have he := div_le_div_of_nonneg_right
    (pow_le_pow_right₀ (by linarith : 1 ≤ R) (by decide : 32 ≤ (70:ℕ))) (sq_nonneg H)
  exact ⟨p*q*r,by positivity,hu,h1.mono he,h2.mono he,h3.mono he,
    line_linear hr hh hm hu h1 h2 hx, line_linear hr hh hn hu h3 h2 hy⟩

#print axioms joint_approx

structure Coeff where
  a : ℝ
  b : ℝ
  c : ℝ
  l : ℝ
  m : ℝ

def Coeff.eval (p : Coeff) (x y : ℝ) :=
  p.a*x^2 + p.b*y^2 + p.c*x*y + p.l*x + p.m*y

def differ (p r : Coeff) (z : Pair) : Coeff :=
  let k := (z.1:ℝ)
  let j := (z.2:ℝ)
  ⟨(p.a-r.a)*k^2+(p.b-r.b)*j^2-(p.c+r.c)*k*j,
   (p.b-r.b)*k^2+(p.a-r.a)*j^2+(p.c+r.c)*k*j,
   (p.c-r.c)*(k^2-j^2)+2*(p.a+r.a-p.b-r.b)*k*j,
   (p.l-r.l)*k-(p.m+r.m)*j,
   (p.m-r.m)*k+(p.l+r.l)*j⟩

theorem differ_eval (p r : Coeff) (z w : Pair) :
    (differ p r z).eval w.1 w.2 =
    p.eval (label z w).x (label z w).y - r.eval (label z w).u (label z w).v := by
  simp only [differ,Coeff.eval,label,Label.x,Label.y,Label.u,Label.v]
  push_cast
  ring

def LineData (H R : ℝ) (p : Coeff) := ThreeLines H R p.a p.c p.b p.l p.m
def CoeffData (H R : ℝ) (q : ℕ) (p : Coeff) := JointApprox H R p.a p.c p.b p.l p.m q

#print axioms differ_eval

theorem common_denominator {H R K : ℝ} (hr : 10 ≤ R) (hh : R^30 ≤ H)
    (hlog : 1 + Real.log (8*H) ≤ R^3) {s : Finset Pair} (hs : DenseBox s K (R^5))
    (p : Pair → Coeff) (h : ∀ z ∈ s, LineData H R (p z)) :
    ∃ q : ℕ, 0 < q ∧ (q:ℝ) ≤ R^30 ∧ ∃ t ⊆ s, DenseBox t K (R^40) ∧
      ∀ z ∈ t, CoeffData H R q (p z) := by
  have hp : 0 < R := by linarith
  have hr1 : 1 ≤ R := by linarith
  let f (z : Pair) : ℕ := if hz : z ∈ s then (joint_approx hr hh hlog (h z hz)).choose else 1
  have hf (z : Pair) (hz : z ∈ s) :
      0 < f z ∧ (f z:ℝ) ≤ R^30 ∧ CoeffData H R (f z) (p z) := by
    unfold f
    rw [dite_eq_left hz]
    exact (joint_approx hr hh hlog (h z hz)).choose_spec
  let u := Icc 1 ⌊R^30⌋₊
  have hmap : Set.MapsTo f ↑s ↑u :=
    fun z hz => mem_Icc.mpr ⟨(hf z hz).1,Nat.le_floor (hf z hz).2.1⟩
  have hne : u.Nonempty := ⟨1,mem_Icc.mpr ⟨le_rfl,Nat.le_floor
    (by rw [Nat.cast_one];exact one_le_pow₀ hr1)⟩⟩
  let v (q : ℕ) := s.filter (fun z => f z = q)
  obtain ⟨q,hq,hmax⟩ := exists_max_image u (fun q => (v q).card) hne
  have hq' := mem_Icc.mp hq
  refine ⟨q,hq'.1,(Nat.le_floor_iff (by positivity)).mp hq'.2,v q,filter_subset _ _,?_,?_⟩
  · refine ⟨hs.1.trans ?_,fun z hz => hs.2 z (mem_filter.mp hz).1⟩
    have hc : s.card ≤ u.card*(v q).card := by
      rw [card_eq_sum_card_fiberwise hmap]
      apply (sum_le_card_nsmul u _ (v q).card hmax).trans
      rw [smul_eq_mul]
    have hu : (u.card:ℝ) ≤ R^30 := by simpa [u,Nat.card_Icc] using Nat.floor_le (by positivity : 0 ≤ R^30)
    calc
      _ ≤ R^5*((u.card:ℝ)*(v q).card) :=
        mul_le_mul_of_nonneg_left (by exact_mod_cast hc) (by positivity)
      _ ≤ R^5*(R^30*(v q).card) := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right hu (by positivity)) (by positivity)
      _ = R^35*(v q).card := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hr1 (by decide)) (by positivity)
  · intro z hz
    obtain ⟨hs',he⟩ := mem_filter.mp hz
    rw [← he]
    exact (hf z hs').2.2

theorem Accurate.unscale {q : ℕ} {x M E : ℝ} (hq : 0 < q)
    (h : Accurate ((q:ℝ)*x) M E) : Accurate x (M*q) E := by
  obtain ⟨d,hd,hd',hh⟩ := h
  refine ⟨d*(q:ℤ),mul_pos hd (by positivity),?_,?_⟩
  · rw [Int.cast_mul,Int.cast_natCast]
    exact mul_le_mul_of_nonneg_right hd' (by positivity)
  · rwa [Int.cast_mul,Int.cast_natCast,mul_assoc]

theorem Accurate.neg {x M E : ℝ} (h : Accurate x M E) : Accurate (-x) M E := by
  obtain ⟨d,hd,hb,a,ha⟩ := h
  refine ⟨d,hd,hb,-a,?_⟩
  rw [Int.cast_neg,mul_neg,neg_sub_neg,abs_sub_comm]
  exact ha

theorem Accurate.add {x y M N E F : ℝ} (hx : Accurate x M E) (hy : Accurate y N F) :
    Accurate (x+y) (M*N) (N*E+M*F) := by simpa only [sub_neg_eq_add] using hx.sub hy.neg

theorem Accurate.half {x M E : ℝ} (h : Accurate x M E) : Accurate (x/2) (2*M) E := by
  obtain ⟨d,hd,hb,a,ha⟩ := h
  refine ⟨2*d,by omega,?_,a,?_⟩
  · push_cast; linarith
  · rw [show ((2*d:ℤ):ℝ)*(x/2) = (d:ℝ)*x by push_cast; ring]
    exact ha

#print axioms common_denominator

theorem pair_recover {x y M E : ℝ} (hM : 5 ≤ M) (hE : 0 ≤ E)
    (ha : Accurate (x+y) M E) (hb : Accurate (x-y) M E) :
    Accurate x (M^4) (M^3*E) ∧ Accurate y (M^4) (M^3*E) := by
  have hm : 2*(M*M) ≤ M^4 := by nlinarith [sq_nonneg (M^2-2)]
  have he : M*E+M*E ≤ M^3*E := by
    rw [← add_mul]
    have h1 := mul_nonneg (by linarith : 0 ≤ M) (by nlinarith : 0 ≤ M^2-2)
    exact mul_le_mul_of_nonneg_right (by linarith) hE
  have hx := (ha.add hb).half.mono hm he
  have hy := (ha.sub hb).half.mono hm he
  rw [show (x+y+(x-y))/2 = x by ring] at hx
  rw [show (x+y-(x-y))/2 = y by ring] at hy
  exact ⟨hx,hy⟩

theorem triple_recover {x y a b M E : ℝ} (hM : 5 ≤ M) (hE : 0 ≤ E)
    (ha : Accurate (x-a) M E) (hb : Accurate (y-b) M E)
    (hc : Accurate (2*(x+a-y-b)) M E) :
    Accurate (x-y) (M^4) (M^3*E) ∧ Accurate (a-b) (M^4) (M^3*E) := by
  have hp : 0 < M := by linarith
  have hm : 2*(2*M*(M*M)) ≤ M^4 := by
    linarith only [mul_le_mul_of_nonneg_right hM (pow_nonneg hp.le 3),pow_nonneg hp.le 3]
  have he : M*M*E+2*M*(M*E+M*E) ≤ M^3*E := by
    linarith only [mul_le_mul_of_nonneg_right hM (by positivity : 0 ≤ M^2*E)]
  have hx := (hc.half.add (ha.sub hb)).half.mono hm he
  have hy := (hc.half.sub (ha.sub hb)).half.mono hm he
  rw [show (2*(x+a-y-b)/2+(x-a-(y-b)))/2 = x-y by ring] at hx
  rw [show (2*(x+a-y-b)/2-(x-a-(y-b)))/2 = a-b by ring] at hy
  exact ⟨hx,hy⟩

def BasicTests (p r : Coeff) (M E F : ℝ) : Prop :=
  Accurate (p.a-r.a) M E ∧ Accurate (p.b-r.b) M E ∧
  Accurate (p.c+r.c) M E ∧ Accurate (p.c-r.c) M E ∧
  Accurate (2*(p.a+r.a-p.b-r.b)) M E ∧
  Accurate (p.l+r.l) M F ∧ Accurate (p.l-r.l) M F ∧
  Accurate (p.m+r.m) M F ∧ Accurate (p.m-r.m) M F

def InternalTests (p : Coeff) (M E F : ℝ) : Prop :=
  Accurate (p.a-p.b) M E ∧ Accurate p.c M E ∧ Accurate p.l M F ∧ Accurate p.m M F

theorem raw_tests {p r : Coeff} {s : Finset Pair} {q : ℕ} {H K U T : ℝ}
    (hu : 100000000 ≤ U) (hk : 1000*U ≤ K) (hH : 1 ≤ H) (hT : 0 ≤ T)
    (ht : K^10*(T/H) ≤ 1) (hq : 0 < q)
    (hs : DenseBox s K U) (h : ∀ z ∈ s,
      let w := differ p r z
      NearZ ((q:ℝ)*w.a) (T/H^2) ∧ NearZ ((q:ℝ)*w.c) (T/H^2) ∧
      NearZ ((q:ℝ)*w.l) (T/H) ∧ NearZ ((q:ℝ)*w.m) (T/H)) :
    BasicTests p r (U^40*q) (U^40*(T/H^2)/K^2) (U^40*(T/H)/K) := by
  have hp : 0 < H := by linarith
  have ht2 : K^10*(T/H^2) ≤ 1 := by
    apply le_trans _ ht
    exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left hT hp (by nlinarith))
      (by positivity)
  have h1 (z : Pair) (hz : z ∈ s) :
      NearZ (((q:ℝ)*(p.a-r.a))*z.1^2+((q:ℝ)*(-(p.c+r.c)))*z.1*z.2+
        ((q:ℝ)*(p.b-r.b))*z.2^2) (T/H^2) := by
    convert (h z hz).1 using 1
    simp only [differ]
    ring
  have h2 (z : Pair) (hz : z ∈ s) :
      NearZ (((q:ℝ)*(p.c-r.c))*z.1^2+((q:ℝ)*(2*(p.a+r.a-p.b-r.b)))*z.1*z.2+
        ((q:ℝ)*(-(p.c-r.c)))*z.2^2) (T/H^2) := by
    convert (h z hz).2.1 using 1
    simp only [differ]
    ring
  have h3 (z : Pair) (hz : z ∈ s) :
      NearZ (((q:ℝ)*(p.l-r.l))*z.1+((q:ℝ)*(-(p.m+r.m)))*z.2) (T/H) := by
    convert (h z hz).2.2.1 using 1
    simp only [differ]
    ring
  have h4 (z : Pair) (hz : z ∈ s) :
      NearZ (((q:ℝ)*(p.m-r.m))*z.1+((q:ℝ)*(p.l+r.l))*z.2) (T/H) := by
    convert (h z hz).2.2.2 using 1
    simp only [differ]
    ring
  obtain ⟨ha,hc,hb⟩ := B6_quadratic hu hk (by positivity) ht2 hs h1
  obtain ⟨hd,he,_⟩ := B6_quadratic hu hk (by positivity) ht2 hs h2
  obtain ⟨hf,hg⟩ := B6_linear hu hk (by positivity) ht hs h3
  obtain ⟨hh,hi⟩ := B6_linear hu hk (by positivity) ht hs h4
  have hc' := (hc.unscale hq).neg
  have hg' := (hg.unscale hq).neg
  rw [neg_neg] at hc' hg'
  exact ⟨ha.unscale hq,hb.unscale hq,hc',hd.unscale hq,he.unscale hq,
    hi.unscale hq,hf.unscale hq,hg',hh.unscale hq⟩

theorem recover_tests {M E F : ℝ} (hM : 5 ≤ M) (hE : 0 ≤ E) (hF : 0 ≤ F) {p r : Coeff}
    (h : BasicTests p r M E F) :
    InternalTests p (M^4) (M^3*E) (M^3*F) ∧ InternalTests r (M^4) (M^3*E) (M^3*F) ∧
    Accurate (p.a-r.a) M E := by
  obtain ⟨ha,hb,hc,hd,he,hf,hg,hh,hi⟩ := h
  obtain ⟨h₁,h₂⟩ := triple_recover hM hE ha hb he
  obtain ⟨h₃,h₄⟩ := pair_recover hM hE hc hd
  obtain ⟨h₅,h₆⟩ := pair_recover hM hF hf hg
  obtain ⟨h₇,h₈⟩ := pair_recover hM hF hh hi
  exact ⟨⟨h₁,h₃,h₅,h₇⟩,⟨h₂,h₄,h₆,h₈⟩,ha⟩

#print axioms raw_tests
#print axioms recover_tests

theorem BasicTests.mono {M E F M' E' F' : ℝ} {p r : Coeff}
    (h : BasicTests p r M E F) (hm : M ≤ M') (he : E ≤ E') (hf : F ≤ F') :
    BasicTests p r M' E' F' := by
  obtain ⟨a,b,c,d,e,f,g,j,k⟩ := h
  exact ⟨a.mono hm he,b.mono hm he,c.mono hm he,d.mono hm he,e.mono hm he,
    f.mono hm hf,g.mono hm hf,j.mono hm hf,k.mono hm hf⟩

theorem InternalTests.mono {M E F M' E' F' : ℝ} {p : Coeff}
    (h : InternalTests p M E F) (hm : M ≤ M') (he : E ≤ E') (hf : F ≤ F') :
    InternalTests p M' E' F' :=
  ⟨h.1.mono hm he,h.2.1.mono hm he,h.2.2.1.mono hm hf,h.2.2.2.mono hm hf⟩

theorem convert_error {H K R N : ℝ} (hr : 1 ≤ R) (hn : 0 < N) (hkn : N ≤ K*H)
    (s : ℕ) : (R^40)^40*(R^70/H^s)/K^s ≤ R^1800/N^s := by
  rw [← mul_div_assoc, div_div, mul_comm (H^s), ← mul_pow,
    ← pow_mul,← pow_add]
  have hpow : R^(40*40+70:ℕ) ≤ R^1800 := pow_le_pow_right₀ hr (by decide)
  exact div_le_div₀ (by positivity) hpow (by positivity)
    (pow_le_pow_left₀ hn.le hkn _)

theorem rescale_error {R : ℝ} (hr : 1 ≤ R) (D : ℝ) (hd : 0 ≤ D) :
    (R^1800)^3 * (R^1800/D) ≤ R^10000/D := by
  rw [← mul_div_assoc,← pow_mul,← pow_add]
  exact div_le_div_of_nonneg_right (pow_le_pow_right₀ hr (by decide)) hd

set_option maxRecDepth 4096 in
theorem B4_from_lines {K H R N : ℝ} (hr : 10 ≤ R) (hh : R^30 ≤ H)
    (hlog : 1 + Real.log (8*H) ≤ R^3) (hk : 1000*R^40 ≤ K)
    (ht : K^10*(R^70/H) ≤ 1) (hn : 0 < N) (hkn : N ≤ K*H)
    {p r : Coeff} {s : Finset Pair} (hs : DenseBox s K (R^5))
    (hl : ∀ z ∈ s, LineData H R (differ p r z)) :
    InternalTests p (R^10000) (R^10000/N^2) (R^10000/N) ∧
    InternalTests r (R^10000) (R^10000/N^2) (R^10000/N) ∧
    Accurate (p.a-r.a) (R^10000) (R^10000/N^2) := by
  have hr1 : 1 ≤ R := by linarith
  have hr0 : 0 < R := by linarith
  have hu : 100000000 ≤ R^40 := by
    calc
      _ = (10:ℝ)^8 := by norm_num
      _ ≤ R^8 := pow_le_pow_left₀ (by positivity) hr 8
      _ ≤ _ := pow_le_pow_right₀ hr1 (by decide)
  obtain ⟨q,hq,hq',t,_,hst,hg⟩ := common_denominator hr hh hlog hs (differ p r) hl
  have hH : 1 ≤ H := (one_le_pow₀ hr1).trans hh
  have hraw := raw_tests (p:=p) (r:=r) hu hk hH (by positivity) ht hq hst
    (fun z hz => ⟨(hg z hz).1,(hg z hz).2.1,(hg z hz).2.2.2⟩)
  have hden : (R^40)^40 * (q:ℝ) ≤ R^1800 := by
    apply (mul_le_mul_of_nonneg_left hq' (by positivity : 0 ≤ (R^40)^40)).trans
    rw [← pow_mul,← pow_add]
    exact pow_le_pow_right₀ hr1 (by decide)
  have he1 := convert_error hr1 hn hkn 1
  simp only [pow_one] at he1
  have hscale := hraw.mono hden (convert_error hr1 hn hkn 2) he1
  have hM : 5 ≤ R^1800 :=
    le_trans (by linarith : 5 ≤ R) (le_self_pow₀ hr1 (by decide))
  obtain ⟨h1,h2,h3⟩ := recover_tests hM (by positivity) (by positivity) hscale
  have hmax : (R^1800)^4 ≤ R^10000 := by
    rw [← pow_mul]
    exact pow_le_pow_right₀ hr1 (by decide)
  have hE := rescale_error hr1 (N^2) (by positivity)
  have hF := rescale_error hr1 N hn.le
  have hbound : R^1800 ≤ R^10000 := pow_le_pow_right₀ hr1 (by decide)
  exact ⟨h1.mono hmax hE hF,h2.mono hmax hE hF,
    h3.mono hbound (div_le_div_of_nonneg_right hbound (sq_nonneg N))⟩

#print axioms B4_from_lines
#check @B4_from_lines

inductive Axis | hor | ver | diag

def coord : Axis → Pair → ℤ
  | .hor => Prod.fst
  | .ver => Prod.snd
  | .diag => Prod.fst

def base : Axis → Pair → ℤ
  | .hor => Prod.snd
  | .ver => Prod.fst
  | .diag => fun w => w.2-w.1

def onSlice : Axis → ℤ → ℤ → Pair
  | .hor => fun m t => (t,m)
  | .ver => fun m t => (m,t)
  | .diag => fun m t => (t,t+m)

theorem slice_coord (d : Axis) (m t : ℤ) : coord d (onSlice d m t) = t := by
  cases d <;> rfl

theorem slice_base (d : Axis) (m t : ℤ) : base d (onSlice d m t) = m := by
  cases d <;> simp [base,onSlice]

theorem slice_inverse (d : Axis) (w : Pair) : onSlice d (base d w) (coord d w) = w := by
  cases d <;> simp [base,coord,onSlice]

def Slices (s : Finset Pair) : Prop :=
  ∀ d m, ∃ (A : ℤ) (L : ℕ), ∀ i : ℤ, onSlice d m i ∈ s ↔ A ≤ i ∧ i < A+L

def InSquare (H : ℝ) (s : Finset Pair) : Prop :=
  ∀ w ∈ s, |(w.1:ℝ)| ≤ H ∧ |(w.2:ℝ)| ≤ H

def planeSum (p : Coeff) (s : Finset Pair) : ℂ :=
  ∑ w ∈ s, phase (p.eval w.1 w.2)

theorem square_bounds {s : Finset Pair} {H : ℝ} (hs : InSquare H s) {w : Pair}
    (hw : w ∈ s) (d : Axis) : |(coord d w:ℝ)| ≤ H ∧ |(base d w:ℝ)| ≤ 2*H := by
  obtain ⟨h1,h2⟩ := hs w hw
  have hp := (abs_nonneg _).trans h1
  cases d
  · exact ⟨h1,by simp only [base]; linarith⟩
  · exact ⟨h2,by simp only [base]; linarith⟩
  · refine ⟨h1,?_⟩
    rw [base,Int.cast_sub]
    exact (abs_sub _ _).trans (by linarith)

theorem tall_slice {s : Finset Pair} {H R : ℝ}
    (hH : 1 ≤ H) (hr : 100 ≤ R) (hs : InSquare H s)
    {p : Coeff} (hp : H^2 ≤ 8*R*‖planeSum p s‖) (d : Axis) :
    ∃ m : ℤ, 4*H/R^3 ≤ ‖planeSum p (s.filter fun w => base d w = m)‖ := by
  let t := side ⌊2*H⌋₊
  let f (m : ℤ) := ‖planeSum p (s.filter fun w => base d w = m)‖
  have ht : t.Nonempty := ⟨0,mem_Icc.mpr ⟨by omega,by omega⟩⟩
  have hm (w : Pair) (hw : w ∈ s) : base d w ∈ t := mem_side_floor (square_bounds hs hw d).2
  obtain ⟨m,_,hmax⟩ := exists_max_image t f ht
  have hcard : (t.card:ℝ) ≤ 5*H := by
    unfold t
    rw [side_card]
    push_cast
    linarith [Nat.floor_le (by linarith : 0 ≤ 2*H)]
  have hsum : ‖planeSum p s‖ ≤ 5*H*f m := by
    unfold planeSum
    rw [← sum_fiberwise_of_maps_to hm]
    apply (norm_sum_le _ _).trans
    apply (sum_le_card_nsmul t f (f m) hmax).trans
    rw [nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right hcard (norm_nonneg _)
  have hr0 : 0 < R := by linarith
  have hH0 : 0 < H := by linarith
  have hh := hp.trans (mul_le_mul_of_nonneg_left hsum (by positivity))
  refine ⟨m,?_⟩
  change 4*H/R^3 ≤ f m
  rw [div_le_iff₀ (by positivity)]
  have h1 : 4*H ≤ f m * (160*R) := by
    apply le_of_mul_le_mul_left _ hH0
    linarith only [hh]
  exact h1.trans (mul_le_mul_of_nonneg_left
    (by nlinarith [mul_nonneg hr0.le (by nlinarith : 0 ≤ R^2-160)])
    (show 0 ≤ f m from norm_nonneg _))

def lineCoeffs (p : Coeff) (d : Axis) (m : ℤ) : ℝ × ℝ × ℝ :=
  match d with
  | .hor => (p.a,p.l+m*p.c,p.b*m^2+p.m*m)
  | .ver => (p.b,p.m+m*p.c,p.a*m^2+p.l*m)
  | .diag => (p.a+p.c+p.b,p.l+p.m+(2*p.b+p.c)*m,p.b*m^2+p.m*m)

theorem slice_poly (p : Coeff) (d : Axis) (m A : ℤ) (i : ℕ) :
    let w := onSlice d m (A+i)
    let g := lineCoeffs p d m
    p.eval w.1 w.2 = linePhase A g.1 g.2.1 g.2.2 i := by
  cases d <;> simp only [onSlice,lineCoeffs,Coeff.eval,linePhase] <;> push_cast <;> ring

theorem large_slice {s : Finset Pair} {H R : ℝ}
    (hH : 1 ≤ H) (hr : 100 ≤ R) (hs : InSquare H s) (hsec : Slices s)
    {p : Coeff} (hp : H^2 ≤ 8*R*‖planeSum p s‖) (d : Axis) :
    ∃ m : ℤ, (∃ w ∈ s, base d w = m) ∧
      LargeLine H R (lineCoeffs p d m).1 (lineCoeffs p d m).2.1 := by
  obtain ⟨m,hm⟩ := tall_slice hH hr hs hp d
  obtain ⟨A,L,hL⟩ := hsec d m
  let u (i : ℕ) := onSlice d m (A+i)
  have hmem (i : ℕ) (hi : i ∈ range L) : u i ∈ s := by
    have hi' := mem_range.mp hi
    exact (hL _).mpr ⟨by omega,by omega⟩
  have he : (∑ i ∈ range L, phase (linePhase A (lineCoeffs p d m).1
        (lineCoeffs p d m).2.1 (lineCoeffs p d m).2.2 i)) =
        planeSum p (s.filter fun w => base d w = m) := by
    refine sum_bij (fun i _ => u i) ?_ ?_ ?_ ?_
    · intro i hi
      exact mem_filter.mpr ⟨hmem i hi,slice_base _ _ _⟩
    · intro i _ j _ hij
      have hx := congrArg (coord d) hij
      simp only [u,slice_coord] at hx
      omega
    · intro w hw
      obtain ⟨hw,hb⟩ := mem_filter.mp hw
      have ht : onSlice d m (coord d w) = w := by rw [← hb,slice_inverse]
      have hx := (hL _).mp (by rw [ht]; exact hw : onSlice d m (coord d w) ∈ s)
      let i := (coord d w - A).toNat
      have hi : i < L := by unfold i; omega
      refine ⟨i,mem_range.mpr hi,?_⟩
      unfold u
      rw [show A + (i:ℤ) = coord d w by unfold i; omega]
      exact ht
    · exact fun i _ => congrArg phase (slice_poly p d m A i).symm
  have hp0 : 0 < H := by linarith
  have hr0 : 0 < R := by linarith
  rw [← he] at hm
  have hpos : 0 < L := by
    by_contra! hn
    rw [show L = 0 by omega] at hm
    simp only [range_zero,sum_empty,norm_zero] at hm
    exact (by positivity : 0 < 4*H/R^3).not_ge hm
  have hlo (i : ℕ) (hi : i ∈ range L) : |(A:ℝ)+i| ≤ H := by
    have h := (square_bounds hs (hmem i hi) d).1
    simpa only [u,slice_coord,Int.cast_add,Int.cast_natCast] using h
  have hz := mem_range.mpr hpos
  refine ⟨m,⟨u 0,hmem 0 hz,slice_base _ _ _⟩,A,L,(lineCoeffs p d m).2.2,?_,hlo,hm⟩
  have h1 := (abs_le.mp (hlo 0 hz)).1
  have h2 := (abs_le.mp (hlo (L-1) (mem_range.mpr (by omega)))).2
  rw [Nat.cast_sub hpos,Nat.cast_one] at h2
  rw [Nat.cast_zero] at h1
  linarith

theorem lines_from_sum {s : Finset Pair} {H R : ℝ}
    (hH : 1 ≤ H) (hr : 100 ≤ R) (hs : InSquare H s) (hsec : Slices s)
    {p : Coeff} (hp : H^2 ≤ 8*R*‖planeSum p s‖) : LineData H R p := by
  obtain ⟨m,⟨w,hw,rfl⟩,h1⟩ := large_slice hH hr hs hsec hp .hor
  obtain ⟨n,⟨v,hv,rfl⟩,h2⟩ := large_slice hH hr hs hsec hp .ver
  obtain ⟨j,_,h3⟩ := large_slice hH hr hs hsec hp .diag
  exact ⟨⟨w.2,(hs w hw).2,h1⟩,⟨v.1,(hs v hv).1,h2⟩,⟨(lineCoeffs p .diag j).2.1,h3⟩⟩

#print axioms lines_from_sum

theorem dense_large_rows {s : Finset Pair} {H R M : ℝ} (hp : 0 < M)
    (hr : 0 < R) (hH : H^2 ≤ 4*M)
    (f : Pair → ℂ) (hf : ∀ z ∈ s, ‖f z‖ ≤ M)
    (hs : (s.card:ℝ)*M ≤ R*(∑ z ∈ s, ‖f z‖)) :
    (s.card:ℝ) ≤ 2*R*((s.filter (fun z => H^2 ≤ 8*R*‖f z‖)).card:ℝ) := by
  have h1 (z : Pair) (hz : z ∈ s) :
      2*R*‖f z‖ ≤ M + if H^2 ≤ 8*R*‖f z‖ then 2*R*M else 0 := by
    split
    · exact le_add_of_nonneg_of_le hp.le (mul_le_mul_of_nonneg_left (hf z hz) (by positivity))
    · linarith
  have h2 := sum_le_sum h1
  rw [← mul_sum,sum_add_distrib,← sum_filter,sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul] at h2
  apply le_of_mul_le_mul_right _ hp
  linarith only [h2,hs]

theorem sublift_square {s : Finset Pair} (hs : s ⊆ lifts N) :
    InSquare (2*radius N) s := by
  intro w hw
  have hp : 0 ≤ 2*radius N := by unfold radius; positivity
  have he := (mem_filter.mp (hs hw)).2
  constructor
  · apply le_of_sq_le_sq _ hp
    rw [sq_abs]
    exact (le_add_of_nonneg_right (sq_nonneg _)).trans he
  · apply le_of_sq_le_sq _ hp
    rw [sq_abs]
    exact (le_add_of_nonneg_left (sq_nonneg _)).trans he

theorem plane_sum_bound (p : Coeff) {s : Finset Pair} (hs : s ⊆ lifts N) :
    ‖planeSum p s‖ ≤ ((lifts N).card:ℝ) := by
  apply (norm_sum_le _ _).trans
  simp only [phase_norm,sum_const,nsmul_eq_mul,mul_one]
  exact_mod_cast card_le_card hs

def crossSum (n : ℕ) (p r : Coeff) (T : Pair → Finset Pair) :=
  ∑ z ∈ slopes n, ∑ w ∈ T z, phase (p.eval (label z w).x (label z w).y -
    r.eval (label z w).u (label z w).v)

def absCrossSum (n : ℕ) (p r : Coeff) (T : Pair → Finset Pair) :=
  ∑ z ∈ slopes n, ‖∑ w ∈ T z, phase (p.eval (label z w).x (label z w).y -
    r.eval (label z w).u (label z w).v)‖

theorem detect_lines {n : ℕ} (hn : 0 < n) (hk : 8 ≤ K n) {R : ℝ}
    (hr : 100 ≤ R) (hc : Cap n R) (p r : Coeff) (T : Pair → Finset Pair)
    (hT : ∀ z ∈ slopes n, T z ⊆ lifts n ∧ Slices (T z))
    (hlarge : ((sample n).card:ℝ) ≤ R*absCrossSum n p r T) :
    ∃ s : Finset Pair, DenseBox s (K n) (R^5) ∧
      ∀ z ∈ s, LineData (2*radius n) R (differ p r z) := by
  let f (z : Pair) := planeSum (differ p r z) (T z)
  have hsum : absCrossSum n p r T = ∑ z ∈ slopes n, ‖f z‖ := by
    simp only [f,planeSum,absCrossSum,differ_eval]
  have hr0 : 0 < R := by linarith
  have hr1 : 1 ≤ radius n := Real.one_le_rpow (by exact_mod_cast hn) (by norm_num)
  have hw : radius n ≤ width n := by
    unfold width
    linarith [Nat.lt_floor_add_one (radius n),show (0:ℝ) ≤ ⌊radius n⌋₊ by positivity]
  have h0 : (2*radius n)^2 ≤ 4*((lifts n).card:ℝ) := by
    nlinarith [many_lifts n]
  have hpos : 0 < ((lifts n).card:ℝ) := by nlinarith
  rw [hsum,sample,card_map,card_product,Nat.cast_mul] at hlarge
  let s := (slopes n).filter (fun z => (2*radius n)^2 ≤ 8*R*‖f z‖)
  have hcount : ((slopes n).card:ℝ) ≤ 2*R*(s.card:ℝ) :=
    dense_large_rows hpos hr0 h0 f (fun z hz => plane_sum_bound _ (hT z hz).1) hlarge
  refine ⟨s,⟨?_,?_⟩,?_⟩
  · apply (slopes_lower n hn hk hr0.le hc).trans
    apply (mul_le_mul_of_nonneg_left hcount (by positivity : 0 ≤ 4*R)).trans
    rw [← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
    have h3 : 8 ≤ R^3 := le_trans (by norm_num : (8:ℝ) ≤ 100^3)
      (pow_le_pow_left₀ (by positivity) hr 3)
    linarith only [mul_le_mul_of_nonneg_right h3 (sq_nonneg R)]
  · intro z hz
    have h := (slope_bounds (mem_filter.mp hz).1).2.2
    rw [modulus_real,lengthSq] at h
    constructor
    · apply le_of_sq_le_sq _ (by linarith : 0 ≤ 2*K n)
      rw [sq_abs]
      nlinarith [sq_nonneg (z.2:ℝ)]
    · apply le_of_sq_le_sq _ (by linarith : 0 ≤ 2*K n)
      rw [sq_abs]
      nlinarith [sq_nonneg (z.1:ℝ)]
  · intro z hz
    obtain ⟨hz,he⟩ := mem_filter.mp hz
    exact lines_from_sum (by linarith) hr (sublift_square (hT z hz).1) (hT z hz).2 he

#print axioms detect_lines

def Rscale (n : ℕ) := (n:ℝ)^(1/10^12:ℝ)

set_option maxRecDepth 4096 in
theorem detection_scales :
    ∀ᶠ n : ℕ in atTop, 100 ≤ Rscale n ∧ 8 ≤ K n ∧ Cap n (Rscale n) ∧
      Rscale n^30 ≤ 2*radius n ∧ 1+Real.log (8*(2*radius n)) ≤ Rscale n^3 ∧
      1000*Rscale n^40 ≤ K n ∧ K n^10*(Rscale n^70/(2*radius n)) ≤ 1 := by
  let e : ℝ := 1/10^12
  let a : ℝ := 1/1000
  let b : ℝ := 999/1000
  have he : 0 < e := by norm_num [e]
  have he1 : e < e*(3:ℕ) := by push_cast; linarith
  have h1 : e*(30:ℕ) < b := by norm_num [e,b]
  have h2 : e*(40:ℕ) < a := by norm_num [e,a]
  have h3 : a*(10:ℕ)+e*(70:ℕ) < b := by norm_num [a,b,e]
  have ht : Tendsto Rscale atTop atTop := (tendsto_rpow_atTop he).comp tendsto_natCast_atTop_atTop
  have ht' : Tendsto K atTop atTop :=
    (tendsto_rpow_atTop (show 0 < a by norm_num [a])).comp tendsto_natCast_atTop_atTop
  filter_upwards [ht.eventually (eventually_ge_atTop 100),
    ht'.eventually (eventually_ge_atTop 8),cap_eventually he,
    absorb 1 h1,absorb 1000 h2,absorb 1 h3,
    absorb (16+1/e) he1,eventually_ge_atTop 1]
    with n hr hk hc hs hu hm hl hn
  have hn' : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have hp : 0 < (n:ℝ) := by exact_mod_cast hn
  have hH : 0 < radius n := by unfold radius; positivity
  rw [one_mul,Real.rpow_mul_natCast hp.le] at hs
  rw [Real.rpow_mul_natCast hp.le] at hu hl
  rw [one_mul,Real.rpow_add hp,Real.rpow_mul_natCast hp.le,Real.rpow_mul_natCast hp.le] at hm
  change Rscale n^30 ≤ radius n at hs
  change K n^10*Rscale n^70 ≤ radius n at hm
  refine ⟨hr,hk,hc,by linarith only [hs,hH],?_,hu,?_⟩
  · have hle : radius n ≤ (n:ℝ) := by
      have h := Real.rpow_le_rpow_of_exponent_le hn' (show b ≤ 1 by norm_num [b])
      rwa [Real.rpow_one] at h
    have h16 : Real.log 16 ≤ 15 := by
      linarith only [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<16)]
    have hu1 := Real.one_le_rpow hn' he.le
    calc
      _ ≤ 1 + Real.log (16*n) := add_le_add le_rfl
        (Real.log_le_log (by positivity) (by linarith only [hle]))
      _ ≤ 16*(n:ℝ)^e + (n:ℝ)^e/e := by
        rw [Real.log_mul (by norm_num : (16:ℝ) ≠ 0) hp.ne']
        rw [← add_assoc]
        exact add_le_add (by linarith only [h16,hu1]) (Real.log_le_rpow_div hp.le he)
      _ = (16+1/e)*(n:ℝ)^e := by ring
      _ ≤ _ := hl
  · rw [← mul_div_assoc,div_le_iff₀ (by positivity)]
    linarith only [hm,hH]

def Detected (n : ℕ) (p r : Coeff) :=
  InternalTests p (Rscale n^10000) (Rscale n^10000/(n:ℝ)^2) (Rscale n^10000/n) ∧
  InternalTests r (Rscale n^10000) (Rscale n^10000/(n:ℝ)^2) (Rscale n^10000/n) ∧
  Accurate (p.a-r.a) (Rscale n^10000) (Rscale n^10000/(n:ℝ)^2)

set_option maxRecDepth 4096 in
theorem B4_slices :
    ∀ᶠ n : ℕ in atTop, ∀ (p r : Coeff) (T : Pair → Finset Pair),
    (∀ z ∈ slopes n, T z ⊆ lifts n ∧ Slices (T z)) →
    ((sample n).card:ℝ) ≤ Rscale n*absCrossSum n p r T → Detected n p r := by
  filter_upwards [detection_scales,eventually_ge_atTop 1] with n hs hn
  obtain ⟨hr,hk,hc,hh,hlog,hu,ht⟩ := hs
  intro p r T hT hlarge
  obtain ⟨s,hbox,hline⟩ := detect_lines hn hk hr hc p r T hT hlarge
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  have hkn : (n:ℝ) ≤ K n * (2*radius n) := by linarith only [scale_product n hn,hn']
  exact B4_from_lines (by linarith only [hr]) hh hlog hu ht hn' hkn hbox hline

#print axioms detection_scales
#print axioms B4_slices
#check @B4_slices

def Along (s : Finset Pair) : Prop :=
  ∀ (d : Axis) (m i j k : ℤ), onSlice d m i ∈ s → onSlice d m k ∈ s →
    i ≤ j → j ≤ k → onSlice d m j ∈ s

theorem slices_of_along {s : Finset Pair} (h : Along s) : Slices s := by
  intro d m
  let r := (s.filter fun w => base d w = m).image (coord d)
  have he (t : ℤ) : onSlice d m t ∈ s ↔ t ∈ r := by
    constructor
    · intro ht
      exact mem_image.mpr ⟨_,mem_filter.mpr ⟨ht,slice_base d m t⟩,slice_coord d m t⟩
    · intro ht
      obtain ⟨w,hw,rfl⟩ := mem_image.mp ht
      obtain ⟨hw,hb⟩ := mem_filter.mp hw
      rwa [← hb,slice_inverse]
  by_cases hne : r.Nonempty
  · let i := r.min' hne
    let k := r.max' hne
    have hi : i ∈ r := min'_mem _ _
    have hk : k ∈ r := max'_mem _ _
    have hik : i ≤ k := min'_le _ _ hk
    refine ⟨i,(k-i+1).toNat,?_⟩
    intro j
    constructor
    · intro hj
      have h1 : i ≤ j := min'_le _ _ ((he j).mp hj)
      have h2 : j ≤ k := le_max' _ _ ((he j).mp hj)
      omega
    · rintro ⟨h1,h2⟩
      exact h d m i j k ((he i).mpr hi) ((he k).mpr hk) h1 (by omega)
  · refine ⟨0,0,fun j => ?_⟩
    rw [he,not_nonempty_iff_eq_empty.mp hne]
    simp only [notMem_empty,false_iff]
    omega

abbrev RealPair := ℝ × ℝ

def embed (w : Pair) : RealPair := (w.1,w.2)

theorem slice_combo (d : Axis) (m i j k : ℤ) (hij : i ≤ j) (hjk : j ≤ k) :
    ∃ a b : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ a+b = 1 ∧
      a • embed (onSlice d m i) + b • embed (onSlice d m k) = embed (onSlice d m j) := by
  by_cases he : i = k
  · have hj : j = i := by omega
    exact ⟨1,0,by norm_num,by norm_num,by norm_num,by simp [hj]⟩
  have hd : 0 < (k:ℝ)-i := by exact_mod_cast (show (0:ℤ)<k-i by omega)
  let a := ((k:ℝ)-j)/(k-i:ℝ)
  let b := ((j:ℝ)-i)/(k-i:ℝ)
  have ha : 0 ≤ a := div_nonneg (by exact_mod_cast sub_nonneg.mpr hjk) hd.le
  have hb : 0 ≤ b := div_nonneg (by exact_mod_cast sub_nonneg.mpr hij) hd.le
  have hsum : a+b = 1 := by unfold a b; field_simp; ring
  have ht : a*i + b*k = (j:ℝ) := by unfold a b; field_simp; ring
  have hm : a*m+b*m = (m:ℝ) := by rw [← add_mul,hsum,one_mul]
  refine ⟨a,b,ha,hb,hsum,?_⟩
  cases d <;> apply Prod.ext <;> simp [embed,onSlice] <;> linarith only [ht,hm]

theorem square_combo {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (h : a+b = 1) (x y : ℝ) :
    (a*x+b*y)^2 ≤ a*x^2+b*y^2 := by
  have he : (a*x+b*y)^2 + a*b*(x-y)^2 = a*x^2+b*y^2 := by
    rw [show b = 1-a by linarith]
    ring
  exact le_of_sub_nonneg (by linarith only [he,show 0 ≤ a*b*(x-y)^2 by positivity])

theorem lift_combo {u v w : Pair} (hu : u ∈ lifts N) (hv : v ∈ lifts N)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (h : a+b = 1)
    (he : a • embed u + b • embed v = embed w) : w ∈ lifts N := by
  have h1 : a*u.1+b*v.1 = (w.1:ℝ) := congrArg Prod.fst he
  have h2 : a*u.2+b*v.2 = (w.2:ℝ) := congrArg Prod.snd he
  have hs : lengthSq w ≤ (2*radius N)^2 := by
    have hB := add_le_add (mul_le_mul_of_nonneg_left (mem_filter.mp hu).2 ha)
      (mul_le_mul_of_nonneg_left (mem_filter.mp hv).2 hb)
    rw [← add_mul,h,one_mul] at hB
    unfold lengthSq at hB ⊢
    rw [← h1,← h2]
    linarith only [hB,square_combo ha hb h u.1 v.1,square_combo ha hb h u.2 v.2]
  have hr : 0 ≤ radius N := by unfold radius; positivity
  refine mem_filter.mpr ⟨mem_product.mpr ⟨side_mem ?_ hr,side_mem ?_ hr⟩,hs⟩
  · exact (le_add_of_nonneg_right (sq_nonneg _)).trans hs
  · exact (le_add_of_nonneg_left (sq_nonneg _)).trans hs

def imageZ (z : Pair) : RealPair →ₗ[ℝ] RealPair :=
  { toFun := fun w => (z.1*w.1+z.2*w.2,z.1*w.2-z.2*w.1)
    map_add' := by intro u v; apply Prod.ext <;> simp <;> ring
    map_smul' := by intro t u; apply Prod.ext <;> simp <;> ring }

def imageW (z : Pair) : RealPair →ₗ[ℝ] RealPair := imageZ (z.1,-z.2)

theorem imageZ_label (z w : Pair) :
    imageZ z (embed w) = (((label z w).x:ℝ),((label z w).y:ℝ)) := by
  simp [imageZ,embed,label,Label.x,Label.y]

theorem imageW_label (z w : Pair) :
    imageW z (embed w) = (((label z w).u:ℝ),((label z w).v:ℝ)) := by
  simp [imageW,imageZ,embed,label,Label.u,Label.v,sub_eq_add_neg]

open Classical in
def clip (n : ℕ) (C D : Set RealPair) (z : Pair) : Finset Pair :=
  (lifts n).filter fun w => imageZ z (embed w) ∈ C ∧ imageW z (embed w) ∈ D

theorem clip_slices {C D : Set RealPair} (hC : Convex ℝ C) (hD : Convex ℝ D)
    (n : ℕ) (z : Pair) : clip n C D z ⊆ lifts n ∧ Slices (clip n C D z) := by
  classical
  refine ⟨filter_subset _ _,slices_of_along ?_⟩
  intro d m i j k hi hk hij hjk
  obtain ⟨a,b,ha,hb,he,hw⟩ := slice_combo d m i j k hij hjk
  obtain ⟨hu,hcu,hdu⟩ := mem_filter.mp hi
  obtain ⟨hv,hcv,hdv⟩ := mem_filter.mp hk
  refine mem_filter.mpr ⟨lift_combo hu hv ha hb he hw,?_,?_⟩
  · rw [← hw,map_add,map_smul,map_smul]
    exact hC hcu hcv ha hb he
  · rw [← hw,map_add,map_smul,map_smul]
    exact hD hdu hdv ha hb he

#print axioms clip_slices

def clippedSum (n : ℕ) (p r : Coeff) (C D : Set RealPair) :=
  crossSum n p r (clip n C D) / ((sample n).card:ℂ)

def clippedAbs (n : ℕ) (p r : Coeff) (C D : Set RealPair) :=
  absCrossSum n p r (clip n C D) / ((sample n).card:ℝ)

set_option maxRecDepth 4096 in
theorem B4_abs :
    ∀ᶠ n : ℕ in atTop, ∀ (p r : Coeff) (C D : Set RealPair),
    Convex ℝ C → Convex ℝ D →
    (Rscale n)⁻¹ < clippedAbs n p r C D → Detected n p r := by
  filter_upwards [B4_slices,detection_scales,eventually_ge_atTop 1] with n h hs hn
  obtain ⟨hr,hk,hc,_⟩ := hs
  have hr0 : 0 < Rscale n := by linarith
  have hp := sample_positive hn hk hr0.le hc
  intro p r C D hC hD hlarge
  apply h p r (clip n C D) (fun z _ => clip_slices hC hD _ _)
  rw [clippedAbs,lt_div_iff₀ hp,← div_eq_inv_mul,
    div_lt_iff₀ hr0,mul_comm _ (Rscale n)] at hlarge
  exact hlarge.le

#print axioms B4_abs
#check @B4_abs

set_option maxRecDepth 4096 in
theorem B4 :
    ∀ᶠ n : ℕ in atTop, ∀ (p r : Coeff) (C D : Set RealPair),
    Convex ℝ C → Convex ℝ D →
    (Rscale n)⁻¹ < ‖clippedSum n p r C D‖ → Detected n p r := by
  filter_upwards [B4_abs] with n h
  intro p r C D hC hD hlarge
  apply h p r C D hC hD
  refine lt_of_lt_of_le hlarge ?_
  rw [clippedSum,clippedAbs,norm_div,Complex.norm_natCast]
  exact div_le_div_of_nonneg_right (norm_sum_le _ _) (Nat.cast_nonneg _)

#print axioms B4
#check @B4

/- Signed completion for the first slot of Q1.  No periodic identifications
   are made at this stage.  The sum includes every integral fourth value. -/
def mixedTest (a b c : Vec N) (w : ℤ → ℝ) :=
  average (sample N) fun p => value a p.x * value b p.y * value c p.u * w p.v

def completion (a b c : Vec N) (r : ℤ) : ℝ :=
  (N:ℝ) * average (sample N) fun p =>
    if p.v = r then value a p.x * value b p.y * value c p.u else 0

theorem support_or_zero (a : Vec N) (x : ℤ) :
    value a x = 0 ∨ (0 < x ∧ x ≤ (N:ℤ)) := by
  unfold value
  split <;> tauto

theorem fourth_support (a b : Vec N) (p : Label) :
    value a p.x = 0 ∨ value b p.y = 0 ∨ p.v ∈ side (2*N) := by
  rcases support_or_zero a p.x with h|⟨hx,hx'⟩
  · exact .inl h
  rcases support_or_zero b p.y with h|⟨hy,hy'⟩
  · exact .inr (.inl h)
  right; right
  have hr : p.x^2 + p.y^2 = p.u^2 + p.v^2 := rotation _ _ _ _
  have hx2 := pow_le_pow_left₀ hx.le hx' 2
  have hy2 := pow_le_pow_left₀ hy.le hy' 2
  have hv : |p.v| ≤ 2*(N:ℤ) := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [sq_abs]
    nlinarith only [hr,hx2,hy2,sq_nonneg p.u,sq_nonneg (N:ℤ)]
  apply mem_Icc.mpr
  push_cast
  exact abs_le.mp hv

theorem completion_support (a b c : Vec N) {r : ℤ} (hr : r ∉ side (2*N)) :
    completion a b c r = 0 := by
  unfold completion average
  rw [sum_eq_zero,zero_div,mul_zero]
  intro p _
  split
  · rename_i he
    rcases fourth_support a b p with h|h|h
    · rw [h,zero_mul,zero_mul]
    · rw [h,mul_zero,zero_mul]
    · exact (hr (he ▸ h)).elim
  · rfl

theorem completion_identity (a b c : Vec N) (w : ℤ → ℝ) :
    (N:ℝ) * mixedTest a b c w =
      ∑ r ∈ side (2*N), completion a b c r * w r := by
  unfold mixedTest completion average
  simp_rw [mul_assoc (N:ℝ),div_mul_eq_mul_div,sum_mul]
  rw [← mul_sum,← sum_div,sum_comm (s := side (2*N))]
  congr 2
  refine sum_congr rfl fun p _ => ?_
  by_cases hv : p.v ∈ side (2*N)
  · simp [ite_mul,hv]
  · rcases fourth_support a b p with h|h|h
    · simp [h]
    · simp [h]
    · exact (hv h).elim

def diagonalCount (n : ℕ) (x r : ℤ) : ℝ :=
  ((sample n).filter fun p => p.x = x ∧ p.v = r).card

theorem signed_inj {p q : Label} (hp : p ∈ sample N) (hx : p.x = q.x)
    (hv : p.v = q.v) (hk : p.k = q.k) (hj : p.j = q.j) : p = q := by
  classical
  have hreg : regular (p.k,p.j) := (mem_filter.mp ((sample_iff _).mp hp).1).2.1
  have h1 : p.k + p.j ≠ 0 := by
    intro he
    apply hreg.2.2
    change p.k = -p.j
    linarith
  have h2 : p.k - p.j ≠ 0 := sub_ne_zero.mpr hreg.2.1
  simp only [Label.x,Label.v,← hk,← hj] at hx hv
  have ha : p.h + p.b = q.h + q.b := by
    apply mul_left_cancel₀ h1
    linarith
  have hb : p.h - p.b = q.h - q.b := by
    apply mul_left_cancel₀ h2
    linarith
  have hh : p.h = q.h := by omega
  have ht : p.b = q.b := by omega
  cases p; cases q
  simp only [Label.mk.injEq]
  exact ⟨hk,hj,hh,ht⟩

theorem diagonal_generic {n : ℕ} {U : ℝ} (hc : Cap (2*n) U) (i : Fin n) {r : ℤ}
    (hr : r ∈ side (2*n)) (hd : root i ≠ r) (hs : root i ≠ -r) :
    diagonalCount n (root i) r ≤ 4*U^2 := by
  let A := (sample n).filter fun p => p.x = root i ∧ p.v = r
  let B := (signedFactors (root i + r)) ×ˢ (signedFactors (root i - r))
  let g (p : Label) := (p.k+p.j,p.k-p.j)
  have ha : root i + r ≠ 0 := by omega
  have hb : root i - r ≠ 0 := by omega
  have hmap : Set.MapsTo g A B := by
    intro p hp
    obtain ⟨_,hx,hv⟩ := mem_filter.mp hp
    refine mem_product.mpr ⟨mem_signed ?_ ha,mem_signed ?_ hb⟩
    · exact ⟨p.h+p.b,by rw [← hx,← hv]; simp only [Label.x,Label.v,g]; ring⟩
    · exact ⟨p.h-p.b,by rw [← hx,← hv]; simp only [Label.x,Label.v,g]; ring⟩
  have hi : Set.InjOn g A := by
    intro p hp q hq h
    obtain ⟨hp,hx,hv⟩ := mem_filter.mp hp
    obtain ⟨_,hx',hv'⟩ := mem_filter.mp hq
    simp only [g,Prod.mk.injEq] at h
    exact signed_inj hp (hx.trans hx'.symm) (hv.trans hv'.symm) (by omega) (by omega)
  have h := card_le_card_of_injOn _ hmap hi
  unfold B at h
  rw [card_product] at h
  have h' : diagonalCount n (root i) r ≤
      ((signedFactors (root i+r)).card:ℝ)*(signedFactors (root i-r)).card := by
    unfold diagonalCount
    exact_mod_cast h
  have hri := mem_Icc.mp hr
  have hix : 0 < root i ∧ root i ≤ (n:ℤ) := by unfold root; omega
  have h1 := signed_bound hc ha (by omega)
  have h2 := signed_bound hc hb (by omega)
  refine h'.trans ?_
  rw [show 4*U^2 = 2*U*(2*U) by ring]
  exact mul_le_mul h1 h2 (by positivity) ((Nat.cast_nonneg _).trans h1)

theorem diagonal_exception {n : ℕ} (hk : 8 ≤ K n) (x r : ℤ) :
    diagonalCount n x r ≤ (9*K n)^2 := by
  classical
  let A := (sample n).filter fun p => p.x = x ∧ p.v = r
  let g (p : Label) := (p.k,p.j)
  have hmap : Set.MapsTo g A (slopes n) := by
    intro p hp
    exact ((sample_iff _).mp (mem_filter.mp hp).1).1
  have hi : Set.InjOn g A := by
    intro p hp q hq h
    obtain ⟨hp,hx,hv⟩ := mem_filter.mp hp
    obtain ⟨_,hx',hv'⟩ := mem_filter.mp hq
    simp only [g,Prod.mk.injEq] at h
    exact signed_inj hp (hx.trans hx'.symm) (hv.trans hv'.symm) h.1 h.2
  have h : diagonalCount n x r ≤ ((slopes n).card:ℝ) :=
    Nat.cast_le.mpr (card_le_card_of_injOn _ hmap hi)
  exact h.trans ((Nat.cast_le.mpr (card_le_card (filter_subset _ _))).trans
    (box_upper (by linarith : 1 ≤ K n)))

#print axioms completion_support
#print axioms completion_identity
#print axioms diagonal_generic
#print axioms diagonal_exception

theorem abs_point_sq {n : ℕ} (hn : 0 < n) {h : Vec n} (hs : Small h) (i : Fin n) :
    K n ^ 2 * |h i| ≤ (n:ℝ) := by
  have hk : K n^4 ≤ (n:ℝ) := by
    have hh := Real.rpow_le_rpow_of_exponent_le (show (1:ℝ) ≤ n by exact_mod_cast hn)
      (show (1/1000:ℝ)*(4:ℕ) ≤ 1 by norm_num)
    rw [Real.rpow_mul_natCast (by positivity),Real.rpow_one] at hh
    exact hh
  unfold Small at hs
  rw [EuclideanSpace.norm_sq_eq] at hs
  simp only [Real.norm_eq_abs] at hs
  have hh : |h i|^2 ≤ (n:ℝ) := le_trans
    (single_le_sum (f:=fun i => |h i|^2) (fun _ _ => sq_nonneg _) (mem_univ i)) hs
  nlinarith [sq_nonneg (K n^2 - |h i|)]

theorem root_card (n : ℕ) (r : ℤ) :
    ((univ.filter fun i : Fin n => root i = r).card:ℝ) ≤ 1 := by
  have h : (univ.filter fun i : Fin n => root i = r).card ≤ 1 := by
    apply card_le_one.mpr
    intro i hi j hj
    have he := (mem_filter.mp hi).2.trans (mem_filter.mp hj).2.symm
    unfold root at he
    apply Fin.ext
    omega
  exact_mod_cast h

theorem signed_fiber {n : ℕ} (hn : 0 < n) (hk : 8 ≤ K n) {U : ℝ}
    (hu : 1 ≤ U) (hc : Cap (2*n) U) {a : Vec n} (ha : Small a)
    {r : ℤ} (hr : r ∈ side (2*n)) :
    (∑ i, diagonalCount n (root i) r * |a i|) ≤ 166*U^2*n := by
  have hb (i : Fin n) : diagonalCount n (root i) r * |a i| ≤
      4*U^2*|a i| + (if root i = r then 81*(n:ℝ) else 0) +
      (if root i = -r then 81*(n:ℝ) else 0) := by
    have h := mul_le_mul_of_nonneg_right (diagonal_exception hk (root i) r) (abs_nonneg (a i))
    have h' : diagonalCount n (root i) r * |a i| ≤ 81*(n:ℝ) := by
      nlinarith only [h,abs_point_sq hn ha i]
    have hp : 0 ≤ 4*U^2*|a i| := by positivity
    split_ifs with he he' he''
    · linarith
    · linarith
    · linarith
    · simpa only [add_zero] using mul_le_mul_of_nonneg_right
        (diagonal_generic hc i hr he he'') (abs_nonneg (a i))
  have hh := sum_le_sum (s := univ) (fun i _ => hb i)
  rw [sum_add_distrib,sum_add_distrib,← mul_sum,← sum_filter,← sum_filter,sum_const,
    sum_const,nsmul_eq_mul,nsmul_eq_mul] at hh
  have h₁ := mul_le_mul_of_nonneg_right (root_card n r) (Nat.cast_nonneg n : (0:ℝ) ≤ n)
  have h₂ := mul_le_mul_of_nonneg_right (root_card n (-r)) (Nat.cast_nonneg n : (0:ℝ) ≤ n)
  have h₃ := mul_le_mul_of_nonneg_left (absSum_le ha) (sq_nonneg U)
  have h₄ := mul_le_mul_of_nonneg_right (show 1 ≤ U^2 by nlinarith) (Nat.cast_nonneg n : (0:ℝ) ≤ n)
  unfold absSum at h₃
  linarith only [hh,h₁,h₂,h₃,h₄]

theorem completion_domination (a b c : Vec N) (hb : Bounded b 1) (hc : Bounded c 1) (r : ℤ) :
    |completion a b c r| ≤ N * ((∑ i, diagonalCount N (root i) r * |a i|) /
      ((sample N).card:ℝ)) := by
  have hsum :
      (∑ p ∈ sample N, if p.v = r then |value a p.x| else 0) =
      ∑ i, diagonalCount N (root i) r * |a i| := by
    have he (p : Label) : (if p.v = r then |value a p.x| else 0) =
        ∑ i, if p.x = root i ∧ p.v = r then |a i| else 0 := by
      rw [value_sum]
      by_cases hv : p.v = r <;> simp [hv]
    simp_rw [he]
    rw [sum_comm]
    refine sum_congr rfl fun i _ => ?_
    rw [← sum_filter,sum_const,nsmul_eq_mul]
    rfl
  rw [completion,average,abs_mul,abs_of_nonneg (Nat.cast_nonneg N),abs_div,
    abs_of_nonneg (Nat.cast_nonneg (sample N).card : (0:ℝ) ≤ (sample N).card),← hsum]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply div_le_div_of_nonneg_right _ (by positivity)
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum ?_)
  intro p _
  split
  · rw [abs_mul,abs_mul]
    exact (mul_le_of_le_one_right (by positivity) (value_le hc _)).trans
      (mul_le_of_le_one_right (abs_nonneg _) (value_le hb _))
  · exact (abs_zero).le

theorem completion_bound {n : ℕ} (hn : 0 < n) (hk : 8 ≤ K n) {U : ℝ}
    (hu : 1 ≤ U) (hc : Cap (2*n) U) {a b c : Vec n}
    (ha : Small a) (hb : Bounded b 1) (hc' : Bounded c 1) (r : ℤ) :
    |completion a b c r| ≤ 664*U^3 := by
  have hp : 0 ≤ U := by linarith
  by_cases hr : r ∈ side (2*n)
  · have hc0 : Cap n U := fun m hm h => hc m hm (by omega)
    have ht := sample_positive hn hk hp hc0
    refine (completion_domination a b c hb hc' r).trans ?_
    rw [← mul_div_assoc,div_le_iff₀ ht]
    refine (mul_le_mul_of_nonneg_left (signed_fiber hn hk hu hc ha hr) (Nat.cast_nonneg n)).trans ?_
    linarith only [mul_le_mul_of_nonneg_left (sample_lower n hn hk hp hc0) (sq_nonneg U)]
  · rw [completion_support a b c hr,abs_zero]
    positivity

#print axioms signed_fiber
#print axioms completion_domination
#print axioms completion_bound

theorem value_square_sum (a : Vec N) (ha : Bounded a 1) (s : Finset ℤ) :
    (∑ r ∈ s, (value a r)^2) ≤ (N:ℝ) := by
  have hb (r : ℤ) : (value a r)^2 ≤ if r ∈ Icc (1:ℤ) N then (1:ℝ) else 0 := by
    split
    · simpa only [sq_abs,one_pow] using pow_le_pow_left₀ (abs_nonneg _) (value_le ha r) 2
    · rename_i h
      rcases support_or_zero a r with hz|hr
      · simp [hz]
      · exact (h (mem_Icc.mpr (by omega))).elim
  refine (sum_le_sum (s := s) (fun r _ => hb r)).trans ?_
  rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one]
  have he : (Icc (1:ℤ) N).card = N := by rw [Int.card_Icc]; omega
  have hsub : (s.filter fun r => r ∈ Icc (1:ℤ) N) ⊆ Icc (1:ℤ) N :=
    fun _ h => (mem_filter.mp h).2
  exact Nat.cast_le.mpr ((card_le_card hsub).trans_eq he)

theorem completion_energy (hn : 0 < N) (a b c d : Vec N) (hd : Bounded d 1) :
    |four (sample N) a b c d|^2 ≤ mixedTest a b c (completion a b c) := by
  have hs := sum_mul_sq_le_sq_mul_sq (side (2*N)) (completion a b c) (value d)
  have ht := hs.trans (mul_le_mul_of_nonneg_left (value_square_sum d hd _) (by positivity))
  have he := completion_identity a b c (completion a b c)
  simp only [← sq] at he
  rw [← completion_identity,← he] at ht
  rw [sq_abs]
  change (mixedTest a b c (value d))^2 ≤ _
  rw [mul_pow] at ht
  apply le_of_mul_le_mul_left _ (by positivity : 0 < (N:ℝ)^2)
  linarith only [ht]

theorem bounded_small {a : Vec N} (ha : Bounded a 1) : Small a := by
  unfold Small
  rw [EuclideanSpace.norm_sq_eq]
  calc
    _ ≤ ∑ _i : Fin N, (1:ℝ) := by
      apply sum_le_sum
      intro i _
      rw [Real.norm_eq_abs]
      simpa only [one_pow] using pow_le_pow_left₀ (abs_nonneg _) (ha i) 2
    _ = _ := by simp

theorem mixed_tail {n : ℕ} (hn : 0 < n) (hk : 8 ≤ K n) {U : ℝ}
    (hu : 1 ≤ U) (hc : Cap n U) {b c : Vec n} (hb : Bounded b 1)
    (hc' : Bounded c 1) (a : Vec n) {w : ℤ → ℝ} {D : ℝ} (hd : 0 < D)
    (hw : ∀ r, |w r| ≤ D) :
    |mixedTest a b c w| ≤ D*(56*U^3)*(absSum a / n) := by
  have hu0 : 0 ≤ U := by linarith
  have hn0 : 0 < (n:ℝ) := by positivity
  have hs := sample_lower n hn hk hu0 hc
  have hp := sample_positive hn hk hu0 hc
  rw [mixedTest,average,abs_div,abs_of_pos hp]
  apply (div_le_iff₀ hp).mpr
  have hprod (p : Label) :
      |value a p.x * value b p.y * value c p.u * w p.v| ≤
        D * (|value c (coords .u p).1| * |value a (coords .u p).2|) := by
    simp only [abs_mul,coords]
    refine (mul_le_mul (mul_le_mul_of_nonneg_right
      (mul_le_of_le_one_right (abs_nonneg _) (value_le hb _)) (abs_nonneg _))
      (hw _) (abs_nonneg _) (by positivity)).trans ?_
    exact le_of_eq (by ring)
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum (fun p _ => hprod p)).trans ?_)
  rw [← mul_sum,grouped]
  refine (mul_le_mul_of_nonneg_left (sum_le_sum (fun l _ => mul_le_mul_of_nonneg_right
    (one_fiber n hn hk hu hc .u c (bounded_small hc') l) (abs_nonneg (a l)))) hd.le).trans ?_
  rw [← mul_sum]
  change D * (14 * U^2 * n * absSum a) ≤ _
  have ha : 0 ≤ absSum a := sum_nonneg fun _ _ => abs_nonneg _
  calc
    _ = D*14*U^2*(absSum a/(n:ℝ))*(n:ℝ)^2 := by field_simp
    _ ≤ D*14*U^2*(absSum a/(n:ℝ))*(4*U*((sample n).card:ℝ)) :=
      mul_le_mul_of_nonneg_left hs (by positivity)
    _ = _ := by ring

#print axioms completion_energy
#print axioms mixed_tail

def boundedFirst (a : Vec N) (D : ℝ) : Vec N := (D^6)⁻¹ • cut (D^6) a

def boundedFourth (a b c : Vec N) (D : ℝ) (r : ℤ) : ℝ :=
  D⁻¹ * completion a b c r

theorem mixed_scale (a b c : Vec N) (D : ℝ) :
    mixedTest (boundedFirst a D) b c (boundedFourth a b c D) =
      (D^7)⁻¹ * mixedTest (cut (D^6) a) b c (completion a b c) := by
  unfold mixedTest average boundedFirst boundedFourth
  rw [← mul_div_assoc,mul_sum]
  congr 1
  refine sum_congr rfl fun p _ => ?_
  simp only [value_smul,← inv_pow]
  ring

theorem mixed_sub (a a' b c : Vec N) (w : ℤ → ℝ) :
    mixedTest (a-a') b c w = mixedTest a b c w - mixedTest a' b c w := by
  simp only [mixedTest,average,value_sub,sub_mul,sum_sub_distrib,sub_div]

theorem truncated_test {n : ℕ} (hn : 0 < n) (hk : 8 ≤ K n) {U D : ℝ}
    (hu : 1 ≤ U) (hc : Cap n U) (hd : 2 ≤ D) (hd' : 56*U^3 ≤ D) {a b c d : Vec n}
    (ha : Small a) (hb : Bounded b 1) (hc' : Bounded c 1) (hd0 : Bounded d 1)
    (hw : ∀ r, |completion a b c r| ≤ D)
    (ht : D⁻¹ ≤ |four (sample n) a b c d|) :
    (D^10)⁻¹ ≤ mixedTest (boundedFirst a D) b c (boundedFourth a b c D) := by
  have hp : 0 < D := by linarith
  have hn0 : 0 < (n:ℝ) := by positivity
  have he := (pow_le_pow_left₀ (inv_pos.mpr hp).le ht 2).trans (completion_energy hn a b c d hd0)
  have ht' : absSum (a - cut (D^6) a) / n ≤ (D^6)⁻¹ := by
    rw [div_le_iff₀ hn0,inv_mul_eq_div,le_div_iff₀ (by positivity),mul_comm]
    exact cut_tail _ ha
  have hl := mixed_tail hn hk hu hc hb hc' (a - cut (D^6) a) hp hw
  rw [mixed_sub] at hl
  have hU : 0 ≤ U := by linarith
  have hl' : mixedTest a b c (completion a b c) -
      mixedTest (cut (D^6) a) b c (completion a b c) ≤ (D^4)⁻¹ := by
    refine (le_abs_self _).trans (hl.trans ?_)
    refine (mul_le_mul_of_nonneg_left ht' (by positivity : 0 ≤ D*(56*U^3))).trans ?_
    refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hd' hp.le)
      (by positivity : 0 ≤ (D^6)⁻¹)).trans ?_
    exact le_of_eq (by field_simp)
  have hd2 : (D^3)⁻¹ + (D^4)⁻¹ ≤ (D⁻¹)^2 := by
    field_simp
    nlinarith
  rw [mixed_scale,le_inv_mul_iff₀ (by positivity)]
  rw [show D^7*(D^10)⁻¹ = (D^3)⁻¹ by field_simp]
  linarith only [he,hl',hd2]

theorem cap_twice {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, Cap (2*n) ((n:ℝ)^ε) := by
  obtain ⟨C,hC,h⟩ := divisor_growth (show 0 < ε/2 by positivity)
  filter_upwards [absorb (C*(4:ℝ)^(ε/2)) (show ε/2 < ε by linarith)] with n hh
  intro m hm hmn
  refine (h m hm).trans ?_
  have hl : (m:ℝ) ≤ 4*n := by exact_mod_cast (show m ≤ 4*n by omega)
  calc
    _ ≤ C*((4*(n:ℝ))^(ε/2)) :=
      mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) hl (by positivity))
        (by linarith)
    _ ≤ _ := by rw [Real.mul_rpow (by norm_num) (by positivity),← mul_assoc]; exact hh

theorem signed_reduction {b : ℝ} (hb : 0 < b) :
    ∀ᶠ n : ℕ in atTop, ∀ a f c g : Vec n,
    Small a → Bounded f 1 → Bounded c 1 → Bounded g 1 →
    (n:ℝ)^(-b) ≤ |four (sample n) a f c g| →
    let D := (n:ℝ)^b
    let w := boundedFourth a f c D
    (∀ r, |completion a f c r| ≤ D) ∧ Bounded (boundedFirst a D) 1 ∧
      (∀ r, |w r| ≤ 1) ∧ (∀ r ∉ side (2*n), w r = 0) ∧
      (D^10)⁻¹ ≤ mixedTest (boundedFirst a D) f c w := by
  have ht : Tendsto K atTop atTop :=
    (tendsto_rpow_atTop (show (0:ℝ)<1/1000 by norm_num)).comp tendsto_natCast_atTop_atTop
  have hd : Tendsto (fun n : ℕ => (n:ℝ)^b) atTop atTop :=
    (tendsto_rpow_atTop hb).comp tendsto_natCast_atTop_atTop
  have he : b/4 * (3:ℕ) < b := by push_cast; linarith
  filter_upwards [ht.eventually (eventually_ge_atTop 8),hd.eventually (eventually_ge_atTop 2),
    cap_twice (show 0 < b/4 by positivity),absorb 664 he,eventually_ge_atTop 1]
    with n hk hD hc h hn
  intro a f c g ha hf hc' hg he'
  let D := (n:ℝ)^b
  let U := (n:ℝ)^(b/4)
  have hp : 0 < D := by unfold D; positivity
  have hu : 1 ≤ U := Real.one_le_rpow (by exact_mod_cast hn) (by positivity)
  rw [Real.rpow_mul_natCast (by positivity)] at h
  have hw (r : ℤ) : |completion a f c r| ≤ D :=
    (completion_bound hn hk hu hc ha hf hc' r).trans h
  refine ⟨hw,normalize (by positivity : 0 < D^6) (cut_bounded (by positivity) a),?_,?_,?_⟩
  · intro r
    change |D⁻¹ * completion a f c r| ≤ 1
    rw [abs_mul,abs_of_pos (inv_pos.mpr hp),inv_mul_le_iff₀ hp,mul_one]
    exact hw r
  · intro r hr
    simp only [boundedFourth,completion_support a f c hr,mul_zero]
  · rw [Real.rpow_neg (by positivity)] at he'
    have hu' : 56*U^3 ≤ D := le_trans
      (mul_le_mul_of_nonneg_right (by norm_num : (56:ℝ) ≤ 664) (by unfold U; positivity)) h
    exact truncated_test hn hk hu (fun m hm hm' => hc m hm (by omega)) hD hu' ha hf hc' hg hw he'

#print axioms truncated_test
#print axioms signed_reduction
#check @signed_reduction

/- A normalized cyclic transform on the support window. The powers of z
   enumerate both possible sign conventions as z runs through the grid. -/
def cyclicRep (n : ℕ) (x : ℤ) := (x + 50*(n:ℤ)) % (100*(n:ℤ)) - 50*(n:ℤ)

def derivative (n : ℕ) (w : ℤ → ℝ) (s : ℕ) (x : ℤ) : ℝ :=
  w x * w (cyclicRep n (x+s))

def shortFT (n : ℕ) (w : ℤ → ℝ) (z : ℂ) :=
  (∑ r ∈ side (2*n), (w r:ℂ)*z^r) / ((100*n:ℕ):ℂ)

def coeff (n : ℕ) (w : ℤ → ℝ) (s : ℕ) (z : ℂ) := shortFT n (derivative n w s) z

def cubeEnergy (n : ℕ) (w : ℤ → ℝ) :=
  (∑ s ∈ range (100*n), ∑ z ∈ grid (100*n), ‖coeff n w s z‖^4) / ((100*n:ℕ):ℝ)

theorem signed_orthog {n : ℕ} (hn : 0 < n) {r t : ℤ}
    (hr : r ∈ side (2*n)) (ht : t ∈ side (2*n)) :
    ∑ z ∈ grid (100*n), z^r*conj (z^t) =
      if r=t then ((100*n:ℕ):ℂ) else 0 := by
  have hp : 0 < 100*n := by omega
  have he : ((100*n:ℕ):ℤ) ∣ r-t ↔ r=t := by
    constructor
    · intro h
      have h1 := mem_Icc.mp hr
      have h2 := mem_Icc.mp ht
      by_contra hne
      have h3 := Int.le_of_dvd (abs_pos.mpr (sub_ne_zero.mpr hne)) ((dvd_abs _ _).mpr h)
      have h4 : |r-t| < ((100*n:ℕ):ℤ) := abs_lt.mpr (by omega)
      exact h4.not_ge h3
    · rintro rfl
      simp
  have ho := grid_ortho hp (r-t)
  simp only [he] at ho
  rw [← ho]
  refine sum_congr rfl fun z hz => ?_
  have h : z^t*conj (z^t) = 1 := by
    rw [Complex.mul_conj,Complex.normSq_eq_norm_sq,norm_zpow,grid_unit hp hz]
    simp
  calc
    _ = z^(r-t)*(z^t*conj (z^t)) := by
      rw [← mul_assoc,← zpow_add₀ (grid_ne hp hz),sub_add_cancel]
    _ = _ := by rw [h,mul_one]

theorem parseval_window {n : ℕ} (hn : 0 < n) (w : ℤ → ℝ) :
    (∑ z ∈ grid (100*n), ‖∑ r ∈ side (2*n), (w r:ℂ)*z^r‖^2) =
      ((100*n:ℕ):ℝ) * ∑ r ∈ side (2*n), (w r)^2 := by
  let m := 100*n
  let A := side (2*n)
  let S (z : ℂ) := ∑ r ∈ A, (w r:ℂ)*z^r
  have he (z : ℂ) : ((‖S z‖^2:ℝ):ℂ) =
      ∑ r ∈ A, ∑ t ∈ A, (w r:ℂ)*w t*(z^r*conj (z^t)) := by
    rw [← Complex.normSq_eq_norm_sq,← Complex.mul_conj]
    unfold S
    rw [map_sum,sum_mul]
    refine sum_congr rfl fun r _ => ?_
    rw [mul_sum]
    refine sum_congr rfl fun t _ => ?_
    rw [map_mul,Complex.conj_ofReal]
    ring
  change (∑ z ∈ grid m, ‖S z‖^2) = (m:ℝ) * ∑ r ∈ A, (w r)^2
  apply Complex.ofReal_injective
  rw [Complex.ofReal_sum,Complex.ofReal_mul,Complex.ofReal_sum,mul_sum]
  simp_rw [he]
  rw [sum_comm]
  refine sum_congr rfl fun r hr => ?_
  rw [sum_comm]
  simp_rw [← mul_sum]
  rw [sum_eq_single_of_mem r hr]
  · rw [signed_orthog hn hr hr,ite_eq_left rfl]
    push_cast
    unfold m
    push_cast
    ring
  · intro t ht hne
    rw [signed_orthog hn hr ht,ite_eq_right hne.symm,mul_zero]

theorem coeff_budget {n : ℕ} (hn : 0 < n) {w : ℤ → ℝ} (hw : ∀ r, |w r| ≤ 1) (s : ℕ) :
    (∑ z ∈ grid (100*n), ‖coeff n w s z‖^2) ≤ 1 := by
  have hp : 0 < ((100*n:ℕ):ℝ) := by positivity
  have hb (r : ℤ) : (derivative n w s r)^2 ≤ 1 := by
    have h : |derivative n w s r| ≤ 1 := by
      rw [derivative,abs_mul]
      exact (mul_le_of_le_one_right (abs_nonneg _) (hw _)).trans (hw _)
    simpa only [sq_abs,one_pow] using pow_le_pow_left₀ (abs_nonneg _) h 2
  have hl := sum_le_sum (s := side (2*n)) (fun r _ => hb r)
  rw [sum_const,nsmul_eq_mul,mul_one,side_card] at hl
  have ht : (∑ r ∈ side (2*n), (derivative n w s r)^2) ≤ ((100*n:ℕ):ℝ) :=
    hl.trans (Nat.cast_le.mpr (by omega))
  simp only [coeff,shortFT,norm_div,Complex.norm_natCast,div_pow]
  rw [← sum_div,parseval_window hn,div_le_iff₀ (by positivity),one_mul,sq]
  exact mul_le_mul_of_nonneg_left ht hp.le

#print axioms signed_orthog
#print axioms parseval_window
#print axioms coeff_budget

/- Retain the Fourier coefficients at or above threshold t. -/
open Classical in
def peaks (n : ℕ) (w : ℤ → ℝ) (s : ℕ) (t : ℝ) : Finset ℂ :=
  (grid (100*n)).filter (fun z => t ≤ ‖coeff n w s z‖)

def portion (n : ℕ) (w : ℤ → ℝ) (s : ℕ) (t : ℝ) :=
  ∑ z ∈ peaks n w s t, ‖coeff n w s z‖^4

theorem peaks_budget {n : ℕ} (hn : 0 < n) {w : ℤ → ℝ} (hw : ∀ r, |w r| ≤ 1)
    (s : ℕ) (t : ℝ) :
    (∑ z ∈ peaks n w s t, ‖coeff n w s z‖^2) ≤ 1 := by
  classical
  exact (sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
    (fun _ _ _ => sq_nonneg _)).trans (coeff_budget hn hw s)

theorem peak_count {n : ℕ} (hn : 0 < n) {w : ℤ → ℝ} (hw : ∀ r, |w r| ≤ 1)
    (s : ℕ) {t : ℝ} (ht : 0 < t) :
    ((peaks n w s t).card:ℝ) ≤ (t^2)⁻¹ := by
  classical
  rw [← one_div,le_div_iff₀ (by positivity)]
  have hh : ∑ _z ∈ peaks n w s t, t^2 ≤ ∑ z ∈ peaks n w s t, ‖coeff n w s z‖^2 :=
    sum_le_sum fun _ hz => pow_le_pow_left₀ ht.le (mem_filter.mp hz).2 2
  rw [sum_const,nsmul_eq_mul] at hh
  exact hh.trans (peaks_budget hn hw s t)

theorem peak_cubes {n : ℕ} (hn : 0 < n) {w : ℤ → ℝ} (hw : ∀ r, |w r| ≤ 1)
    (s : ℕ) (t : ℝ) :
    (∑ z ∈ peaks n w s t, ‖coeff n w s z‖^3) ≤ 1 := by
  have h := peaks_budget hn hw s t
  refine le_trans (sum_le_sum ?_) h
  intro z hz
  have h₁ := (single_le_sum (f := fun z => ‖coeff n w s z‖^2)
    (fun _ _ => sq_nonneg _) hz).trans h
  have h₂ : ‖coeff n w s z‖ ≤ 1 := by nlinarith
  rw [pow_succ]
  exact mul_le_of_le_one_right (sq_nonneg _) h₂

theorem cutoff_loss {n : ℕ} (hn : 0 < n) {w : ℤ → ℝ} (hw : ∀ r, |w r| ≤ 1)
    (s : ℕ) (t : ℝ) :
    (∑ z ∈ grid (100*n), ‖coeff n w s z‖^4) ≤ portion n w s t + t^2 := by
  classical
  have h (z : ℂ) : ‖coeff n w s z‖^4 ≤
      (if t ≤ ‖coeff n w s z‖ then ‖coeff n w s z‖^4 else 0) +
        t^2*‖coeff n w s z‖^2 := by
    split
    · exact le_add_of_nonneg_right (by positivity)
    · rename_i he
      rw [zero_add,show (4:ℕ) = 2+2 by decide,pow_add]
      exact mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (norm_nonneg _) (le_of_not_ge he) 2) (sq_nonneg _)
  have hsum := sum_le_sum (s := grid (100*n)) (fun z _ => h z)
  rw [sum_add_distrib,← sum_filter,← mul_sum] at hsum
  exact hsum.trans (add_le_add le_rfl (mul_le_of_le_one_right (sq_nonneg _) (coeff_budget hn hw s)))

def retained (n : ℕ) (w : ℤ → ℝ) (t : ℝ) :=
  (∑ s ∈ range (100*n), portion n w s t) / ((100*n:ℕ):ℝ)

theorem cube_loss {n : ℕ} (hn : 0 < n) {w : ℤ → ℝ} (hw : ∀ r, |w r| ≤ 1)
    (t : ℝ) : cubeEnergy n w ≤ retained n w t + t^2 := by
  have h := sum_le_sum (s := range (100*n)) (fun s _ => cutoff_loss hn hw s t)
  rw [sum_add_distrib,sum_const,nsmul_eq_mul,card_range] at h
  unfold cubeEnergy retained
  have hp : 0 < ((100*n:ℕ):ℝ) := by positivity
  refine (div_le_div_of_nonneg_right h hp.le).trans ?_
  rw [add_div,mul_div_cancel_left₀ _ hp.ne']

#print axioms peak_count
#print axioms peak_cubes
#print axioms cube_loss

def dualTerm (n : ℕ) (w : ℤ → ℝ) (s : ℕ) (z : ℂ) (r : ℤ) :=
  w (cyclicRep n (r+s)) * (z^r*conj (coeff n w s z)).re * ‖coeff n w s z‖^2

def dual (n : ℕ) (w : ℤ → ℝ) (t : ℝ) (r : ℤ) :=
  (∑ s ∈ range (100*n), ∑ z ∈ peaks n w s t, dualTerm n w s z r) / ((100*n:ℕ):ℝ)

theorem dual_term_sum {n : ℕ} (hn : 0 < n) (w : ℤ → ℝ) (s : ℕ) (z : ℂ) :
    ∑ r ∈ side (2*n), w r * dualTerm n w s z r =
      ((100*n:ℕ):ℝ)*‖coeff n w s z‖^4 := by
  let m := 100*n
  let c := coeff n w s z
  have hp : (m:ℂ) ≠ 0 := by exact_mod_cast (show m ≠ 0 by unfold m; omega)
  have h : (∑ r ∈ side (2*n), (derivative n w s r:ℂ)*z^r) = (m:ℂ)*c := by
    unfold c coeff shortFT
    change _ = (m:ℂ)*(_ / (m:ℂ))
    rw [mul_div_cancel₀ _ hp]
  have he : (∑ r ∈ side (2*n), derivative n w s r * (z^r * conj c).re) =
      (m:ℝ)*‖c‖^2 := by
    have h' := congrArg (fun a : ℂ => (a*conj c).re) h
    change ((∑ r ∈ side (2*n), (derivative n w s r:ℂ)*z^r)*conj c).re =
      ((m:ℂ)*c*conj c).re at h'
    rw [sum_mul,Complex.re_sum,mul_assoc (m:ℂ),Complex.mul_conj,
      Complex.normSq_eq_norm_sq] at h'
    simp only [mul_assoc] at h'
    simpa only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,Complex.natCast_re,
      Complex.natCast_im,zero_mul,sub_zero] using h'
  calc
    _ = (∑ r ∈ side (2*n), derivative n w s r * (z^r * conj c).re) * ‖c‖^2 := by
      rw [sum_mul]
      refine sum_congr rfl fun r _ => ?_
      unfold dualTerm derivative c
      ring
    _ = _ := by rw [he]; unfold m c; ring

theorem dual_sum {n : ℕ} (hn : 0 < n) (w : ℤ → ℝ) (t : ℝ) :
    ∑ r ∈ side (2*n), w r * dual n w t r =
      ((100*n:ℕ):ℝ)*retained n w t := by
  simp only [dual,retained,← mul_div_assoc,mul_sum,← sum_div]
  rw [sum_comm]
  congr 1
  refine sum_congr rfl fun s _ => ?_
  rw [sum_comm,portion,mul_sum]
  exact sum_congr rfl fun z _ => dual_term_sum hn w s z

theorem dual_test {n : ℕ} (hn : 0 < n) (a b c : Vec n) {D : ℝ}
    (hd : 0 < D) (t : ℝ) :
    mixedTest a b c (dual n (boundedFourth a b c D) t) =
      100*D*retained n (boundedFourth a b c D) t := by
  let w := boundedFourth a b c D
  have he (r : ℤ) : completion a b c r = D*w r := by
    unfold w boundedFourth
    rw [mul_inv_cancel_left₀ hd.ne']
  apply mul_left_cancel₀ (by positivity : (n:ℝ) ≠ 0)
  rw [completion_identity]
  simp_rw [he,mul_assoc D,← mul_sum]
  rw [dual_sum hn]
  push_cast
  unfold w
  ring

#print axioms dual_term_sum
#print axioms dual_sum
#print axioms dual_test

/- Two *unproved propositions*. The first specializes Q3. The second starts
   at the translated dual test of Q4 and runs through Q8. -/
def CubeGoal : Prop :=
  ∀ b : ℝ, 0 < b → b ≤ 1/10^60 → ∀ᶠ n : ℕ in atTop,
    ∀ (a f c : Vec n) (w : ℤ → ℝ),
      Bounded a 1 → Bounded f 1 → Bounded c 1 →
      (∀ r, |w r| ≤ 1) → (∀ r ∉ side (2*n), w r = 0) →
      (((n:ℝ)^b)^10)⁻¹ ≤ |mixedTest a f c w| →
      (n:ℝ)^(-(8*10^9*b)) ≤ cubeEnergy n w

def RecoveryGoal : Prop :=
  ∀ b : ℝ, 0 < b → b ≤ 1/10^60 → ∀ᶠ n : ℕ in atTop,
    ∀ a f c : Vec n, Small a → Bounded f 1 → Bounded c 1 →
      let D := (n:ℝ)^b
      let w := boundedFourth a f c D
      let t := (n:ℝ)^(-(10^11*b))
      (∀ r, |completion a f c r| ≤ D) →
      (∀ r, |w r| ≤ 1) → (∀ r ∉ side (2*n), w r = 0) →
      (∀ s, ((peaks n w s t).card:ℝ) ≤ (t^2)⁻¹) →
      (∀ s, (∑ z ∈ peaks n w s t, ‖coeff n w s z‖^3) ≤ 1) →
      (n:ℝ)^(-(10^10*b)) ≤ mixedTest a f c (dual n w t) →
      ∃ p q r : ℝ, (n:ℝ)*(n:ℝ)^(-(10^48*b)) ≤ ⟪a, wave n p q r⟫

theorem retained_lower {n : ℕ} (hn : 0 < n) {w : ℤ → ℝ} (hw : ∀ r, |w r| ≤ 1)
    {t J : ℝ} (ht : 2*t^2 ≤ J) (hJ : J ≤ cubeEnergy n w) :
    J ≤ 2 * retained n w t := by
  linarith only [ht,hJ,cube_loss hn hw t]

theorem inverse_from_cube (Q : CubeGoal) (R : RecoveryGoal) : InverseGoal := by
  apply inverse_by_symmetry
  intro b hb hb'
  have h₁ : (-(10^11*b))*(2:ℕ) < -(10^10*b) := by push_cast; linarith
  have h₂ : -(10^10*b) ≤ -(8*10^9*b) := by linarith
  filter_upwards [Q b hb hb',R b hb hb',signed_reduction hb,absorb 2 h₁,
    eventually_ge_atTop 1] with n hQ hR hs ht hn
  intro a c f g ha hc hf hg hl
  let D := (n:ℝ)^b
  let w := boundedFourth a f c D
  let t := (n:ℝ)^(-(10^11*b))
  have hn' : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have hd : 1 ≤ D := Real.one_le_rpow hn' hb.le
  have hp : 0 < t := by unfold t; positivity
  obtain ⟨hw₀,ha',hw,hw',hh⟩ := hs a f c g ha hf hc hg hl
  have hcube := hQ _ _ _ _ ha' hf hc hw hw' (hh.trans (le_abs_self _))
  refine hR a f c ha hf hc hw₀ hw hw' (fun s => peak_count hn hw s hp)
    (fun s => peak_cubes hn hw s t) ?_
  rw [Real.rpow_mul_natCast (by positivity)] at ht
  have hJ := (Real.rpow_le_rpow_of_exponent_le hn' h₂).trans hcube
  have hL : (n:ℝ)^(-(10^10*b)) ≤ 2*retained n w t :=
    retained_lower hn hw ht hJ
  have hr : 0 ≤ retained n w t := by
    have h0 : (0:ℝ) ≤ (n:ℝ)^(-(10^10*b)) := by positivity
    linarith only [h0,hL]
  rw [dual_test hn _ _ _ (show 0 < D by linarith)]
  exact hL.trans (mul_le_mul_of_nonneg_right (by linarith only [hd]) hr)

theorem power_from_cube (Q : CubeGoal) (R : RecoveryGoal) (B : ModelGoal) : Target :=
  power_bound (inverse_from_cube Q R) B

#print axioms inverse_from_cube
#print axioms power_from_cube
#check @inverse_from_cube
#check @power_from_cube

#print axioms of_roots
#print axioms negative_answer
#print axioms rotation
end IndependentPowerAudit
