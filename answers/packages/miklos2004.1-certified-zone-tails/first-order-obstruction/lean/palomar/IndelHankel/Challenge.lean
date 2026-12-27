import IndelHankel.Defs

noncomputable section

open MeasureTheory
open scoped BigOperators
set_option autoImplicit false

namespace IndelHankelChallenge

open IndelHankel

/-- Lemma 1, after removing silent steps and summing first-tape symbols. -/
theorem finite_state_rank {S m : ℕ} (a b : Fin S → ℝ)
    (D : Matrix (Fin S) (Fin S) ℝ) :
    Matrix.rank (hankel m (unaryWeight a b D)) ≤ S := by
  sorry

/-- Theorem 1, with the rank characterized by the number of available support points. -/
theorem mixture_rank_characterization
    (ν : Measure ℝ) [IsFiniteMeasure ν]
    (hν : ∀ᵐ x ∂ν, x ∈ Set.Ico (0 : ℝ) 1)
    (hfin : Integrable (fun x : ℝ => ((1-x)⁻¹)^2) ν)
    (gamma : ℝ) (hγ : 0 < gamma ∧ gamma < 1) (m r : ℕ) (hr : r ≤ m) :
    r ≤ Matrix.rank (hankel m (derivative gamma (mixtureRate ν))) ↔
      ∃ e : Fin r ↪ ℝ, ∀ i, Supported ν (e i) := by
  sorry

/-- Theorem 2 in its finite witness form. The right derivative is Eq. (2) of the draft. -/
theorem first_order_error (S m : ℕ) (F : ℝ → ℕ → ℝ) (g : ℕ → ℝ)
    (hF : AtZero F g) (hrank : S < Matrix.rank (hankel m g)) :
    ∃ c t₀ : ℝ, 0 < c ∧ 0 < t₀ ∧
      ∀ (t : ℝ), 0 < t → t < t₀ → ∀ f : ℕ → ℝ,
        Matrix.rank (hankel m f) ≤ S →
          ∃ n : ℕ, 1 ≤ n ∧ n ≤ 2*m-1 ∧ c*t ≤ |f n - F t n| := by
  sorry

/-- Corollary 2, the exact whole-window rate for the heavy-tailed example. -/
theorem heavy_rate_telescopes (n : ℕ) (hn : 1 ≤ n) :
    wholeRate heavyRate n = 1 / (n : ℝ) := by
  sorry

/-- Corollary 2, the explicit determinant/trace witness constant. -/
theorem heavy_error_constant
    (S : ℕ) (gamma : ℝ) (hγ : 0 < gamma ∧ gamma < 1)
    (F : ℝ → ℕ → ℝ) (hF : AtZero F (derivative gamma heavyRate)) :
    let m := S+1
    0 < heavyConstant m gamma ∧
      ∃ t₀ : ℝ, 0 < t₀ ∧
        ∀ (t : ℝ), 0 < t → t < t₀ → ∀ f : ℕ → ℝ,
          Matrix.rank (hankel m f) ≤ S →
            ∃ n : ℕ, 1 ≤ n ∧ n ≤ 2*S+1 ∧
              heavyConstant m gamma*t ≤ |f n - F t n| := by
  sorry

end IndelHankelChallenge
