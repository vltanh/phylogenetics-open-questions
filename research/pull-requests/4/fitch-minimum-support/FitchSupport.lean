import FitchSupport.Character
import FitchSupport.Odd
import FitchSupport.Even
import FitchSupport.Transient
import FitchSupport.Tables

namespace FitchSupport

/-- A sequence of literal singleton optima together with its infinite even-alphabet tail. -/
theorem even_tree_result {p : ℕ} (hp : 0 < p) (a : Fin (2*p)) :
    ∃ f : ℕ → ℕ,
      (∀ h, (∀ t : Coloring (Fin (2*p)) h, call t = {a} → f h ≤ count a t) ∧
            (∃ t : Coloring (Fin (2*p)) h, call t = {a} ∧ count a t = f h)) ∧
      ∃ N, ∀ h ≥ N, Central p f h := by
  refine ⟨value (2*p) (by omega), ?_, eventual_central hp (value_law _)⟩
  intro h
  simpa using exact_singleton a h

theorem odd_tree_result {p : ℕ} (hp : 0 < p) (a : Fin (2*p-1)) (h : ℕ) :
    (∀ t : Coloring (Fin (2*p-1)) h, call t = {a} → oddCount p h ≤ count a t) ∧
    (∃ t : Coloring (Fin (2*p-1)) h, call t = {a} ∧ count a t = oddCount p h) := by
  simpa [odd_closed_form hp] using exact_singleton a h

end FitchSupport
