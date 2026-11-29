module

public import LikelihoodFaces.Main
public import LikelihoodFaces.Average

@[expose] public section

namespace LikelihoodFaces
open scoped BigOperators
noncomputable section
variable {V E : Type*} {r : ℕ} [Fintype E] [DecidableEq E]

theorem likelihood_le (d : Data V E r) {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1)
    {q : E → ℝ} (hq : Admissible q) : likelihood d a q ≤ a ^ minimumCount d :=
  weighted_average_le hq (coefficient d a) (a ^ minimumCount d)
    (coefficient_le d ha0 ha1)

/-- All potentially exponentially many supported endpoint cuts reduce to the
two extreme cuts: saturated edges and all edges with positive parameter. -/
theorem likelihood_eq_iff (d : Data V E r) {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1)
    {q : E → ℝ} (hq : Admissible q) :
    likelihood d a q = a ^ minimumCount d ↔
      Valid d (saturated q) ∧ componentCount d (positive q) = minimumCount d := by
  classical
  rw [likelihood, weighted_average_eq_iff hq (coefficient d a) (a ^ minimumCount d)
    (coefficient_le d ha0.le ha1.le)]
  constructor
  · intro h
    exact ⟨((coefficient_eq_iff d ha0 ha1 _).mp
      (h _ (weight_saturated_pos hq))).1,
      ((coefficient_eq_iff d ha0 ha1 _).mp (h _ (weight_positive_pos hq))).2⟩
  · rintro ⟨hv, hk⟩ C hw
    obtain ⟨hSC, hCD⟩ := (weight_pos_iff hq C).mp hw
    have hvc : Valid d C := valid_mono d hSC hv
    apply (coefficient_eq_iff d ha0 ha1 C).mpr
    refine ⟨hvc, Nat.le_antisymm ?_ (minimumCount_le d hvc)⟩
    exact hk ▸ componentCount_mono d hCD

/-- Complete classification, including every boundary and every fractional
parameter vector, for all finite numbers of edges and character states. -/
theorem maximizes_iff (d : Data V E r) {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1)
    {q : E → ℝ} (hq : Admissible q) :
    Maximizes d a q ↔
      Valid d (saturated q) ∧ componentCount d (positive q) = minimumCount d := by
  rw [← likelihood_eq_iff d ha0 ha1 hq]
  constructor
  · intro hm
    obtain ⟨q', hq', heq⟩ := maximum_attained d a
    have hh := hm.2 q' hq'
    rw [heq] at hh
    exact le_antisymm (likelihood_le d ha0.le ha1.le hq) hh
  · intro heq
    refine ⟨hq, fun q' hq' => ?_⟩
    rw [heq]
    exact likelihood_le d ha0.le ha1.le hq'

/-- Specialization to the r-state uniform component-colouring probability. -/
theorem symmetric_maximizers (d : Data V E r) (hr : 2 ≤ r)
    {q : E → ℝ} (hq : Admissible q) :
    Maximizes d (r : ℝ)⁻¹ q ↔
      Valid d (saturated q) ∧ componentCount d (positive q) = minimumCount d := by
  have hrNat : 1 < r := lt_of_lt_of_le (by decide) hr
  have hr1 : (1 : ℝ) < r := Nat.one_lt_cast.mpr hrNat
  have hr0 : (0 : ℝ) < r := zero_lt_one.trans hr1
  have ha0 : (0 : ℝ) < (r : ℝ)⁻¹ := inv_pos.mpr hr0
  have ha1 : (r : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ hr1
  exact maximizes_iff d ha0 ha1 hq

/-- Exact parameter magnitudes inside (0,1) do not affect optimality. -/
theorem same_support_same_optimality (d : Data V E r) {a : ℝ}
    (ha0 : 0 < a) (ha1 : a < 1) {q q' : E → ℝ}
    (hq : Admissible q) (hq' : Admissible q')
    (hs : saturated q = saturated q') (hp : positive q = positive q') :
    Maximizes d a q ↔ Maximizes d a q' := by
  rw [maximizes_iff d ha0 ha1 hq, maximizes_iff d ha0 ha1 hq', hs, hp]

end
end LikelihoodFaces
