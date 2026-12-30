module

public import RareDiscordance.ScoreEvolution

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped BigOperators
open MeasureTheory

namespace RareDiscordance


variable {X : Type*} [Fintype X] {q : X → X → ℕ} {p : X → ℝ} {L : ℕ}

/-- `prop:projection` The pair-survival score and the unresolved decoder give the triple law. -/
theorem phase_projection (hq : Falling q) (hp : Within q L p)
    (U : X → ℝ) (hU : ∀ x, (∑ z, q x z * U z) - risk q x * U x = -1 * U x)
    (i : Fin 3) (t : ℝ) (ht : 0 ≤ t) :
    channel (fun x => triple i (U x)) (propagateBranch q p L (Real.exp (-t))) =
      triple i (Real.exp (-t) * meanScore p U) := by
  have hl := branch_law hq hp (Real.exp (-t))
    ⟨(Real.exp_pos _).le, Real.exp_le_one_iff.mpr (by linarith)⟩
  have h := branch_mode hq hp U (-1) hU t
  rw [neg_one_mul] at h
  rw [← h]
  funext j
  by_cases hj : j = i
  · simp only [channel, triple, hj, ite_true, mul_sub, mul_one, ← mul_div_assoc,
      Finset.sum_sub_distrib, ← Finset.sum_div, hl.2, meanScore]
    congr 2
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun x _ => by ring
  · simp only [channel, triple, hj, ite_false, meanScore, ← mul_div_assoc, ← Finset.sum_div]

end RareDiscordance
