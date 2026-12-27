module

public import FixedTierMixing.Congestion

set_option autoImplicit false

@[expose] public section

namespace FixedTierMixing.Proof

open Finset
open scoped Classical

variable {V : Type*} [Fintype V] [DecidableEq V] {N : V → Finset V}
  {P R : Kernel V} {μ : V → ℝ} {b H : ℝ} {s : ℕ}

lemma simulated_row (q : Markov R) (p : Reversible P μ)
    (hp : 0 < b) (low : EdgeFloor P μ N b) (high : ∀ v, μ v ≤ H)
    (sim : ∀ x y, 0 < R x y → Reach N univ s x y) (f : V → ℝ) (x : V) :
    b * localEnergy R μ f x ≤
      H * (s : ℝ) * ∑ z ∈ ball N s x, localEnergy P μ f z := by
  let E := (s : ℝ) * ∑ z ∈ ball N s x, localEnergy P μ f z
  have he : 0 ≤ E := mul_nonneg (Nat.cast_nonneg _)
    (sum_nonneg fun _ _ => local_nonneg p f _)
  rw [mul_assoc]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (high x) he)
  calc
    _ ≤ ∑ y, μ x * R x y * E := by
      rw [localEnergy,mul_sum]
      refine sum_le_sum fun y _ => ?_
      rcases (q.pos x y).eq_or_lt with eq|lt
      · simp [← eq]
      rw [mul_left_comm b]
      exact mul_le_mul_of_nonneg_left (localized_path N P μ p b hp low f _ s x y
        (reach_ball (sim x y lt))) (mul_nonneg (p.full _).le lt.le)
    _ = _ := by rw [← sum_mul,← mul_sum,q.rows,mul_one]

/-- `lem:simulation` -/
theorem simulate_comparison {V : Type*} [Fintype V] (N : V → Finset V)
    (d s : ℕ) (g : MoveGraph N d) (P R : Kernel V) (μ : V → ℝ)
    (p : Reversible P μ) (q : Markov R) (b H A : ℝ)
    (hp : 0 < b) (hh : 0 ≤ H) (ha : 0 ≤ A)
    (low : EdgeFloor P μ N b) (high : ∀ v, μ v ≤ H)
    (sim : ∀ x y, 0 < R x y → Reach N univ s x y)
    (comp : Comparison R μ A) :
    Comparison P μ (A * H * s * ballBound d s / b) := by
  have bound (f : V → ℝ) :
      b * energy R μ f ≤ H * s * ((ballBound d s : ℝ) * energy P μ f) := by
    rw [energy,mul_sum]
    refine (sum_le_sum fun x _ => simulated_row q p hp low high sim f x).trans ?_
    rw [← mul_sum]
    exact mul_le_mul_of_nonneg_left (overlap (ball N s) _ (degree_ball_bound N d s g.degree)
      (ball_symm g) _ (local_nonneg p f)) (by positivity)
  intro f
  obtain ⟨c,hc⟩ := comp f
  refine ⟨c,hc.trans ?_⟩
  rw [div_mul_eq_mul_div,le_div_iff₀ hp]
  nlinarith only [mul_le_mul_of_nonneg_left (bound f) ha]

end FixedTierMixing.Proof
