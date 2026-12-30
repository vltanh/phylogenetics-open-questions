module

public import RareDiscordance.BranchEquation

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped BigOperators
open MeasureTheory

namespace RareDiscordance


variable {X : Type*} [Fintype X] {q : X → X → ℕ} {p : X → ℝ} {L : ℕ}

lemma forward_mode (q : X → X → ℕ) (f : X → ℝ) (c : ℝ)
    (hf : ∀ x, (∑ z, q x z * f z) - risk q x * f x = c * f x)
    (v : X → ℝ) :
    meanScore (forward q v) f = c * meanScore v f := by
  simp only [meanScore, forward, incoming, sub_mul, Finset.sum_sub_distrib,
    Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  simp only [mul_assoc, ← Finset.mul_sum, ← mul_sub, hf x]
  ring

/-- `prop:scores` A score with fixed drift multiplier has exponential mean evolution. -/
theorem branch_mode (hq : Falling q) (hp : Within q L p) (f : X → ℝ) (c : ℝ)
    (hf : ∀ x, (∑ z, q x z * f z) - risk q x * f x = c * f x) (t : ℝ) :
    meanScore (propagateBranch q p L (Real.exp (-t))) f =
      Real.exp (c * t) * meanScore p f := by
  let u := fun s => meanScore (propagateBranch q p L (Real.exp (-s))) f
  have hu (s) : HasDerivAt u (c * u s) s := by
    refine (HasDerivAt.fun_sum (u := Finset.univ) (fun z _ =>
      (branch_forward hq hp z s).mul_const (f z))).congr_deriv ?_
    exact forward_mode q f c hf _
  have hd (s) : HasDerivAt (fun r => u r * Real.exp (-(c * r))) 0 s := by
    refine ((hu s).fun_mul (((hasDerivAt_id' s).const_mul c).fun_neg.exp)).congr_deriv ?_
    ring
  have he := is_const_of_deriv_eq_zero (fun s => (hd s).differentiableAt)
    (fun s => (hd s).deriv) t 0
  have h₀ : u 0 = meanScore p f := by simp [u, (branch_endpoints q p L).1]
  simp only [h₀, mul_zero, neg_zero, Real.exp_zero, mul_one, Real.exp_neg,
    ← div_eq_mul_inv] at he
  rw [div_eq_iff (Real.exp_pos _).ne', mul_comm] at he
  exact he

/-- `prop:scores` Harmonic scores keep their means through the terminal layer. -/
theorem terminal_conservation (hq : Falling q) (hp : Within q L p) (f : X → ℝ)
    (hf : ∀ x, (∑ z, q x z * f z) = risk q x * f x) :
    meanScore (propagateBranch q p L 0) f = meanScore p f := by
  have h (k : ℕ) (hk : k ≤ L) : meanScore (layers q p L k) f = meanScore p f := by
    induction k with
    | zero => rfl
    | succ k ih =>
      have hu := forward_mode q f 0 (fun x => by rw [hf, sub_self, zero_mul])
        (layers q p L k)
      have hp' : 0 < ((L - k : ℕ) : ℝ) := by exact_mod_cast Nat.sub_pos_of_lt hk
      rw [meanScore, zero_mul] at hu
      simp only [layer_forward hq hp k (Nat.le_of_succ_le hk), mul_assoc, ← Finset.mul_sum,
        sub_mul, Finset.sum_sub_distrib] at hu
      exact (sub_eq_zero.mp ((mul_eq_zero.mp hu).resolve_left hp'.ne')).trans
        (ih (Nat.le_of_succ_le hk))
  rw [(branch_endpoints q p L).2, h L le_rfl]

end RareDiscordance
