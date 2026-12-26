import Rates.Defs

set_option autoImplicit false

namespace RatesChallenge

open Rates

theorem augmented_generator {A : Type} [Fintype A] [DecidableEq A]
    (p : Params A) (hp : p.Valid) :
    (∀ i j, i ≠ j → 0 ≤ augmented p i j) ∧ (∀ i, ∑ j, augmented p i j = 0) := by
  sorry

theorem marked_valid {A T : Type} [Fintype A] [Fintype T] [DecidableEq T]
    (p : Params A) (hp : p.Valid) : (markedParams (T := T) p).Valid := by
  sorry

theorem convolution_local {A : Type} (w : Word A) (f g f' g' : Series A)
    (hf : ∀ u, Contains w u → f u = f' u) (hg : ∀ u, Contains w u → g u = g' u) :
    convolution f g w = convolution f' g' w := by
  sorry

theorem trace_projects {A : Type} (history : History A) (w : TracedWord A) (e : Edit A)
    (validSubstitution : ∀ i a, e = .substitution i a → i < w.length) :
    (editTrace history w e).2.map Prod.fst = editWord (w.map Prod.fst) e := by
  sorry

theorem column_stochastic {A : Type} [Fintype A] [DecidableEq A]
    (p : Params A) (valid : p.Valid) (t : ℝ) (nonneg : 0 ≤ t) :
    (∀ i j, 0 ≤ columnP p t i j) ∧ (∀ i, ∑ j, columnP p t i j = 1) ∧
      (∀ i, 0 < columnP p t i i) := by
  sorry

theorem unit_alphabet_defect :
    let p : Params Unit := ⟨fun _ _ => 0, fun _ => 1, 1, fun _ => 1⟩
    let t := Real.log 2 / 2
    endpoint p (t + t) [] [] - (∑' w, endpoint p t [] w * endpoint p t w []) =
      (17 : ℝ) / 488 := by
  sorry

theorem poisson_normalized (q : ℝ) (hq : 0 ≤ q) :
    (∀ n, 0 ≤ Rates.poisson q n) ∧ (∑' n, Rates.poisson q n) = 1 := by
  sorry

end RatesChallenge
