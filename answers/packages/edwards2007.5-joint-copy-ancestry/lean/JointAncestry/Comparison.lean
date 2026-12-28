module

public import JointAncestry.ComparisonDefs
public import JointAncestry.Laws

@[expose] public section
noncomputable section
open scoped Classical
namespace JointAncestry

theorem affinity_strict {X : Type*} [Fintype X] (p r : Law X)
    (h : ∃ x, p.prob x ≠ r.prob x) :
    0 ≤ affinity p r ∧ affinity p r < 1 := by
  obtain ⟨z,hz⟩ := h
  have e : Real.sqrt (p.prob z) ≠ Real.sqrt (r.prob z) := by
    intro he
    apply hz
    rw [← Real.sq_sqrt (p.positive z),← Real.sq_sqrt (r.positive z),he]
  have hpos : 0 < ∑ x, (Real.sqrt (p.prob x) - Real.sqrt (r.prob x))^2 :=
    Finset.sum_pos' (fun i _ => sq_nonneg _)
      ⟨z,Finset.mem_univ z,sq_pos_of_ne_zero (sub_ne_zero.mpr e)⟩
  have hi : ∀ x, (Real.sqrt (p.prob x) - Real.sqrt (r.prob x))^2 =
      p.prob x + r.prob x - 2 * Real.sqrt (p.prob x * r.prob x) := by
    intro x
    rw [sub_sq,Real.sq_sqrt (p.positive x),Real.sq_sqrt (r.positive x),
      Real.sqrt_mul (p.positive x)]
    ring
  simp only [hi,Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum,
    p.total,r.total] at hpos
  exact ⟨Finset.sum_nonneg fun _ _ => Real.sqrt_nonneg _,by unfold affinity; linarith⟩

theorem affinity_product {X : Type*} [Fintype X] (p r : Law X) (n : ℕ) :
    affinity (independent p n) (independent r n) = (affinity p r)^n := by
  unfold affinity
  simp only [independent,← Finset.prod_mul_distrib]
  have he : ∀ f : Fin n → X, Real.sqrt (∏ i, p.prob (f i) * r.prob (f i)) =
      ∏ i, Real.sqrt (p.prob (f i) * r.prob (f i)) := by
    intro f
    exact Real.sqrt_prod _ fun i _ => mul_nonneg (p.positive _) (r.positive _)
  simp only [he]
  rw [← Fintype.prod_sum (fun _ : Fin n => fun x => Real.sqrt (p.prob x * r.prob x))]
  simp

theorem comparison {X : Type*} [Fintype X] (p r : Law X) (a b : ℝ)
    (ha : 0 < a) (hb : 0 ≤ b) (n : ℕ) :
    risk (independent p n) (outranks p r a b n) ≤ Real.sqrt (b/a) * (affinity p r)^n := by
  rw [← affinity_product]
  unfold affinity risk avg
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro xs _
  let u := (independent p n).prob xs
  let v := (independent r n).prob xs
  have hu : 0 ≤ u := (independent p n).positive xs
  dsimp only
  split
  · rename_i h
    rw [mul_one,← Real.sqrt_mul (div_nonneg hb ha.le)]
    have ht : u ≤ b/a*v := by
      rw [div_mul_eq_mul_div,le_div_iff₀ ha,mul_comm]
      exact h
    have hi := mul_le_mul_of_nonneg_left ht hu
    have : u^2 ≤ b/a * (u*v) := by linarith
    exact (Real.sqrt_sq hu).symm.le.trans (Real.sqrt_le_sqrt this)
  · rw [mul_zero]
    exact mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)


end JointAncestry
end
