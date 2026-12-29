module
public import ClockRegions.Experiment
import Mathlib.Tactic
@[expose] public noncomputable section
namespace ClockRegions
open Finset Filter Topology
open scoped Classical

variable {X : Type} [Fintype X]

theorem positive_shift (A : Family X) (d : ℝ) (pos : 0 < d)
    (p : X → ℝ) (hp : p ∈ A.laws) (x : X) : 0 < addNoise d p x := by
  exact add_pos_of_nonneg_of_pos ((A.valid _ hp).1 x) (sq_pos_of_pos pos)

theorem maximize (A B : Family X) (d : ℝ) :
    ∃ p ∈ A.laws, ∃ q ∈ B.laws,
    ∀ u ∈ A.laws, ∀ v ∈ B.laws,
      affinity (addNoise d u) (addNoise d v) ≤ affinity (addNoise d p) (addNoise d q) := by
  let f := fun t : (X → ℝ) × (X → ℝ) => affinity (addNoise d t.1) (addNoise d t.2)
  have hc : Continuous f := by
    unfold f affinity addNoise
    fun_prop
  obtain ⟨⟨p,q⟩,h,opt⟩ := (A.closedBounded.prod B.closedBounded).exists_isMaxOn
    (A.someLaw.prod B.someLaw) hc.continuousOn
  exact ⟨p,h.1,q,h.2,fun u hu v hv => opt (show (u,v) ∈ A.laws ×ˢ B.laws from ⟨hu,hv⟩)⟩

theorem reverse_affinity (p q : X → ℝ) : affinity p q = affinity q p := by
  exact sum_congr rfl fun _ _ => mul_comm _ _

omit [Fintype X] in
theorem weight_bound (p q : X → ℝ) (hp : ∀ x, 0 < p x) (hq : ∀ x, 0 < q x) (x : X) :
    0 < weight p q x ∧ weight p q x * weight q p x = 1 := by
  unfold weight
  have ha := Real.sqrt_pos.mpr (hp x)
  have hb := Real.sqrt_pos.mpr (hq x)
  exact ⟨div_pos hb ha,by field_simp⟩

theorem compare_weights (A B : Family X) (r : ℝ) (g h : X → ℝ)
    (a : supported A g r) (b : supported B h r)
    (prod : ∀ x, 0 < g x ∧ g x * h x = 1) :
    errors A B r (fun x => 1 ≤ g x) := by
  have pos (x : X) : 0 < h x := by
    exact pos_of_mul_pos_right (by rw [(prod x).2]; norm_num) (prod x).1.le
  constructor
  · intro p hp
    refine le_trans ?_ (a p hp)
    rw [eventMass, sum_filter]
    apply sum_le_sum
    intro x _
    have nn := (A.valid _ hp).1 x
    split
    · exact le_mul_of_one_le_right nn (by assumption)
    · exact mul_nonneg nn (prod x).1.le
  · intro q hq
    refine le_trans ?_ (b q hq)
    rw [eventMass, sum_filter]
    apply sum_le_sum
    intro x _
    have nn := (B.valid _ hq).1 x
    split
    · next hx =>
      apply le_mul_of_one_le_right nn
      apply le_of_mul_le_mul_left _ (prod x).1
      rw [mul_one, (prod x).2]
      exact (lt_of_not_ge hx).le
    · exact mul_nonneg nn (pos x).le

end ClockRegions
