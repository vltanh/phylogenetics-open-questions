module

public import CriticalCensus.Translate
public import CriticalCensus.Composition

@[expose] public noncomputable section

namespace CriticalCensus

open MeasureTheory

theorem covariance_symm {d : ℕ} (M : Channel (d+1)) (π : Vec (d+1)) :
    (innovation M π).transpose = innovation M π := by
  ext i j
  simp only [Matrix.transpose_apply, innovation]
  apply Finset.sum_congr rfl
  intro a _
  by_cases h : i = j
  · subst i; rfl
  · simp [h, Ne.symm h, mul_comm]

def GaussianRules {d : ℕ} (B W : Channel d) (H : ℕ) (C : ℝ) : Prop :=
  (∀ r, H ≤ r → ∀ f, box f → Measurable f → box (transition B W r f)) ∧
  (∀ h ≥ H, ∀ r ≥ H, ∀ f, box f → Measurable f →
    transition B W h (transition B W r f) = transition B W (h+r) f) ∧
  (∀ K : ℝ, 0 < K → leverage B W H K → ∀ r ≥ H, ∀ f, box f → Measurable f →
    quadraticError (C * K / ((r:ℝ)+1)) (transition B W r f)) ∧
  (∀ K : ℝ, 0 < K → leverage B W H K → ∀ r ≥ H, ∀ f, box f → Measurable f → ∀ x y,
    |transition B W r f x - transition B W r f y| ≤
       C * Real.sqrt K * ‖x - y‖ / Real.sqrt ((r:ℝ)+1))

theorem gaussian_rules {d H : ℕ} {B W : Channel d} (hd : 0 < d)
    (hH : 0 < H) (hs : W.transpose = W) (ho : observed B W H) :
    ∃ D : ℝ, 0 < D ∧ GaussianRules B W H D := by
  sorry

end CriticalCensus
