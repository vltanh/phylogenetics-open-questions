module
public import WeightedFit.Basic
@[expose] public section
namespace WeightedFit
open scoped BigOperators

/-- This is exactly the maximal interval where every edge of the family is positive. -/
theorem fibre_positive_iff (t : ℝ) :
    Positive (fibre t) ↔ -(1:ℝ)/29 < t ∧ t < (1:ℝ)/25 := by
  constructor
  · intro h
    have h0 := h 0; have h4 := h 4
    norm_num [fibre] at h0 h4
    constructor <;> linarith
  · rintro ⟨hlo, hhi⟩ i
    fin_cases i <;> norm_num [fibre] <;> linarith

/-- All fifteen induced normalized quartet weights are constant on the family. -/
theorem fibre_profile (t : ℝ) (ht : -(1:ℝ)/29 < t ∧ t < (1:ℝ)/25)
    (q : Fin 15) : catWeight (fibre t) q = profile q := by
  have hp := (fibre_positive_iff t).2 ht
  have hd : catP (fibre t) q + 2*catI (fibre t) q ≠ 0 := by
    have hI := catI_pos hp q
    have hP := catP_pos hp q
    positivity
  apply (div_eq_iff hd).2
  fin_cases q <;> norm_num [catI, catP, fibre, profile] <;> ring

/-- Distinct family parameters are not related by a uniform change of scale. -/
theorem fibre_homothetic_iff (s t : ℝ) : Homothetic (fibre s) (fibre t) ↔ s=t := by
  constructor
  · rintro ⟨r, hr, h⟩
    have hx := h 6; have hy := h 7
    norm_num [fibre] at hx hy
    rw [← hx] at hy
    linarith
  · intro h
    subst t
    exact ⟨1, by norm_num, fun i => by ring⟩

/-- The actual weighted-fit formula is one on every pair in the positive fibre. -/
theorem fibre_fit_one (s t : ℝ)
    (hs : -(1:ℝ)/29 < s ∧ s < (1:ℝ)/25)
    (ht : -(1:ℝ)/29 < t ∧ t < (1:ℝ)/25)
    (a : Fin 15 → Fin 3) :
    weightedFit a a (catWeight (fibre s)) (catWeight (fibre t)) = 1 := by
  have heq : catWeight (fibre s) = catWeight (fibre t) := by
    funext q
    rw [fibre_profile s hs, fibre_profile t ht]
  rw [heq]
  apply weightedFit_self
  have hp := (fibre_positive_iff t).2 ht
  have h0 : 0 < catWeight (fibre t) 0 := by
    unfold catWeight
    have hI := catI_pos hp 0
    have hP := catP_pos hp 0
    positivity
  have hsum : 0 < ∑ q : Fin 15, 2*(catWeight (fibre t) q)^2 := by
    apply Finset.sum_pos'
    · intro q hq
      positivity
    · exact ⟨0, Finset.mem_univ _, by positivity⟩
  exact ne_of_gt hsum

end WeightedFit
