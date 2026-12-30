module
public import ObservedEwens.Law
import Mathlib.Tactic

public noncomputable section
namespace ObservedEwens
open Polynomial
open scoped BigOperators

variable {n : ℕ} {Y : Type*} [Fintype Y]

private theorem eq_from_positive (p q : ℝ[X])
    (h : ∀ t : ℝ, 0 < t → p.eval t = q.eval t) : p = q :=
  p.eq_of_infinite_eval_eq q ((Set.Ioi_infinite (0 : ℝ)).mono fun t ht => h t ht)

private theorem obs_pos (A : Channel n Y) {y : Y} (hy : possible A y) {t : ℝ} (ht : 0 < t) :
    0 < observed A t y := by
  rw [observed_formula]
  exact div_pos (eval_pos A hy ht) (normalizer_pos n ht)

private theorem obs_impossible (A : Channel n Y) {y : Y} (hy : ¬ possible A y) (t : ℝ) :
    observed A t y = 0 := by
  have hz (b : Latent n) : A.readout b y = 0 :=
    le_antisymm (le_of_not_gt fun h => hy ⟨b,h⟩) (A.nonneg b y)
  simp [observed, hz]

/-- Equal normalized coefficient vectors classify parameter-independent pairwise likelihood ratios. -/
theorem ratio_iff (A : Channel n Y) {y v : Y} (hy : possible A y) (hv : possible A v) :
    (∀ t : ℝ, 0 < t → observed A t y / observed A t v = observed A 1 y / observed A 1 v) ↔
      profile A y = profile A v := by
  have point (t : ℝ) (ht : 0 < t) :
      (observed A t y / observed A t v = observed A 1 y / observed A 1 v) ↔
      (profile A y).eval t = (profile A v).eval t := by
    simp only [observed_formula, profile, eval_mul, eval_C]
    field_simp [(normalizer_pos n ht).ne', (normalizer_pos n zero_lt_one).ne',
      (eval_pos A hv ht).ne', (eval_pos A hv zero_lt_one).ne', (eval_pos A hy zero_lt_one).ne']
  exact ⟨fun h => eq_from_positive _ _ fun t ht => (point t ht).mp (h t ht),
    fun h t ht => (point t ht).mpr (congrArg (eval t) h)⟩

theorem sufficient_iff {Z : Type*} [DecidableEq Z] (A : Channel n Y) (s : Y → Z) :
    Sufficient A s ↔ ∀ y v, possible A y → possible A v → s y = s v →
      profile A y = profile A v := by
  classical
  have fiberPos {t : ℝ} (ht : 0 < t) {y : Y} (hy : possible A y) :
      0 < ∑ v ∈ fibre s y, observed A t v := by
    apply Finset.sum_pos'
    · exact fun i _ => (probability_law A ht).1 i
    · exact ⟨y, by simp [fibre], obs_pos A hy ht⟩
  constructor
  · intro h y v hy hv hs
    apply (ratio_iff A hy hv).1
    intro t ht
    have h₁ := h y hy t ht
    have h₂ := h v hv t ht
    have hf : fibre s v = fibre s y := by simp [fibre, hs]
    rw [hf] at h₂
    have hz := (fiberPos ht hy).ne'
    have ho := (fiberPos zero_lt_one hy).ne'
    calc
      observed A t y / observed A t v =
          (observed A t y / (∑ i ∈ fibre s y, observed A t i)) /
          (observed A t v / (∑ i ∈ fibre s y, observed A t i)) := by
            field_simp [hz, (obs_pos A hv ht).ne']
      _ = _ := by rw [h₁, h₂]; field_simp [ho, (obs_pos A hv zero_lt_one).ne']
  · intro h y hy t ht
    apply (div_eq_div_iff (fiberPos ht hy).ne' (fiberPos zero_lt_one hy).ne').2
    simp only [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro v hv
    by_cases hp : possible A v
    · have he := (ratio_iff A hy hp).2 (h y v hy hp (Finset.mem_filter.mp hv).2.symm) t ht
      exact (div_eq_div_iff (obs_pos A hp ht).ne' (obs_pos A hp zero_lt_one).ne').mp he
    · simp [obs_impossible A hp]

/-- The normalized coefficient vector itself gives parameter-free conditioning. -/
theorem profile_sufficient (A : Channel n Y) : Sufficient A (profile A) :=
  (sufficient_iff A _).2 fun _ _ _ _ h => h

/-- Checking each latent count characterizes every rejection rule of exact conditional size.
The undivided identity also handles zero-mass cells. -/
theorem exact_size_iff (A : Channel n Y) (cell : Finset Y) (r : Y → ℝ) (a : ℝ) :
    (∀ t : ℝ, 0 < t → ∑ y ∈ cell, r y * observed A t y =
      a * ∑ y ∈ cell, observed A t y) ↔
    ∀ k : ℕ, ∑ y ∈ cell, r y * (numerator A y).coeff k =
      a * ∑ y ∈ cell, (numerator A y).coeff k := by
  let lhs : ℝ[X] := ∑ y ∈ cell, C (r y) * numerator A y
  let rhs : ℝ[X] := C a * ∑ y ∈ cell, numerator A y
  have point (t : ℝ) (ht : 0 < t) :
      (∑ y ∈ cell, r y * observed A t y = a * ∑ y ∈ cell, observed A t y) ↔
      lhs.eval t = rhs.eval t := by
    simp only [observed_formula, mul_div_assoc', ← Finset.sum_div, lhs, rhs, eval_mul,
      eval_C, eval_finsetSum]
    field_simp [(normalizer_pos n ht).ne']
  have coef (k : ℕ) : lhs.coeff k = rhs.coeff k ↔
      ∑ y ∈ cell, r y * (numerator A y).coeff k = a * ∑ y ∈ cell, (numerator A y).coeff k := by
    simp only [lhs, rhs, finsetSum_coeff, coeff_C_mul]
  constructor
  · intro h k
    have he := eq_from_positive lhs rhs (fun t ht => (point t ht).mp (h t ht))
    exact (coef k).mp (congrArg (fun p : ℝ[X] => p.coeff k) he)
  · intro h t ht
    have he : lhs = rhs := AddMonoidAlgebra.ext (Finsupp.ext fun k => (coef k).mpr (h k))
    exact (point t ht).mpr (congrArg (eval t) he)

end ObservedEwens
