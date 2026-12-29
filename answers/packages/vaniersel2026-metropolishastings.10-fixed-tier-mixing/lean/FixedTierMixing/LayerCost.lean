module

public import FixedTierMixing.Incidence

set_option autoImplicit false

@[expose] public section

namespace FixedTierMixing.Proof

open Finset
open scoped Classical

variable {V : Type*} [Fintype V] {N : V → Finset V} {P : Kernel V}
  {μ : V → ℝ} {b : ℝ} {S T : Finset V} {R : ℕ}

lemma layer_cost (p : Reversible P μ) (hb : 0 < b) (low : EdgeFloor P μ N b)
    (f : V → ℝ) (c : ℝ) (next : StepCover N R S T) :
    let g := fun x => b * (f x - c)^2
    energy P μ f + ∑ x ∈ S, g x ≤
      (4 + 2 * (R : ℝ)) * (energy P μ f + ∑ y ∈ T, g y) := by
  intro g
  obtain ⟨k,hk,a,steps,rev⟩ := next
  have pos (x : V) : 0 ≤ g x := mul_nonneg hb.le (sq_nonneg _)
  have outgoing : ∀ x ∈ S \ T, (k : ℝ) * g x ≤
      2 * localEnergy P μ f x + 2 * ∑ y ∈ a x, g y := by
    intro x hx
    exact branch_cost p hb low f c x (a x) (steps x hx).2.1 k (steps x hx).1
  have h₁ := sum_le_sum outgoing
  rw [← mul_sum,sum_add_distrib] at h₁
  conv_rhs at h₁ => lhs; rw [← mul_sum]
  conv_rhs at h₁ => rhs; rw [← mul_sum]
  have h₂ : (∑ x ∈ S \ T, localEnergy P μ f x) ≤ energy P μ f :=
    sum_le_univ_sum_of_nonneg (local_nonneg p f)
  have h₃ := reverse_sum a g pos (fun x hx => (steps x hx).2.2) _ rev
  rw [Nat.cast_mul] at h₃
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have c₁ : ∑ x ∈ S \ T, g x ≤
      2 * energy P μ f + 2 * R * ∑ y ∈ T, g y := by
    apply le_of_mul_le_mul_left _ (zero_lt_one.trans_le hk')
    nlinarith only [h₁,h₂,h₃,mul_le_mul_of_nonneg_right hk' (energy_nonneg p f)]
  have y : 0 ≤ ∑ x ∈ T, g x := sum_nonneg fun x _ => pos x
  nlinarith only [c₁,split_overlap g pos S T,energy_nonneg p f,y,
    mul_nonneg (Nat.cast_nonneg R) (energy_nonneg p f)]

/-- `lem:layers` -/
theorem layers_cost {V : Type*} [Fintype V]
    (N : V → Finset V) (P : Kernel V) (μ : V → ℝ) (p : Reversible P μ)
    (b : ℝ) (hb : 0 < b) (low : EdgeFloor P μ N b)
    (f : V → ℝ) (c : ℝ) (S T : Finset V) (R L : ℕ) (layers : Layers N R L S T) :
    let g := fun x => b * (f x - c)^2
    energy P μ f + ∑ x ∈ S, g x ≤
      (4 + 2 * (R : ℝ))^L * (energy P μ f + ∑ y ∈ T, g y) := by
  intro g
  induction layers with
  | done sub =>
    rw [pow_zero,one_mul]
    exact add_le_add le_rfl (sum_le_sum_of_subset_of_nonneg sub
      (fun _ _ _ => mul_nonneg hb.le (sq_nonneg _)))
  | step next _ ih =>
    refine (layer_cost p hb low f c next).trans ?_
    rw [pow_succ',mul_assoc]
    exact mul_le_mul_of_nonneg_left ih (by positivity)

end FixedTierMixing.Proof
