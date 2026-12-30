module

public import FitchCompletion.Approximation

@[expose] public section

namespace FitchCompletion

/-- `lem:mark` A deepest marked prefix decides each incoming arc. -/
theorem deepest_mark_characterization {V : Type} (T : MarkedTree V) (y : V) :
    ∃ q : List Nat, q <+: T.path y ∧ (q = [] ∨ q ∈ T.marks) ∧
      (∀ p ∈ T.marks, p <+: T.path y → p <+: q) ∧
      ∀ x, T.arc x y ↔ x ≠ y ∧ ¬ q <+: T.path x := by
  obtain ⟨q, hq, hm, hmax⟩ := deepest_mark T y
  exact ⟨q, hq, hm, hmax, fun x => arc_deepest T x y q hq hm hmax⟩

/-- `lem:amplify` Amplification preserves tournaments. -/
theorem tournament_input {n M : Nat} (G : Digraph (Fin n)) (hT : Tournament G) :
    Tournament (@amplify n M G) := by
  exact amplify_tournament G hT

end FitchCompletion
