module

public import QuartetOracle.Reach
public import QuartetOracle.ProjectionDefs

@[expose] public section

namespace QuartetOracle

local instance (b : Bool) (x y : Fin 6) : Decidable (theta b x y) := by
  unfold theta
  infer_instance

private theorem two_steps {i j k : Fin 6} {b : Bool} {P : Fin 6 → Prop}
    (hi : P i) (e : theta b i j) (hj : P j) (f : theta b j k) (hk : P k) :
    Reach (theta b) P i k :=
  (Reach.edge hi e hj).tail f hk

private theorem gate {V : Type} {E : Graph V} {P : V → Prop} {x y z : V}
    (h : Reach E P x y) (ne : x ≠ y) (only : ∀ v, E x v → P v → v = z) : P z := by
  suffices x = y ∨ P z from this.resolve_left ne
  clear ne
  induction h with
  | refl => exact Or.inl rfl
  | tail h e hp ih =>
    rcases ih with eq | hz
    · subst eq
      exact Or.inr ((only _ e hp) ▸ hp)
    · exact .inr hz

theorem theta_parallel (b : Bool) :
    Quartet (theta b) 2 3 4 5 := by
  let P := fun x : Fin 6 => x = 2 ∨ x = 3
  refine ⟨P, Reach.edge (by decide) (by cases b <;> decide) (by decide), ?_⟩
  cases b
  · exact two_steps (j := 0) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact Reach.edge (by decide) (by decide) (by decide)

theorem theta_aligned (b : Bool) :
    Quartet (theta b) 2 4 3 5 := by
  let P := fun x : Fin 6 => x = 0 ∨ x = 2 ∨ x = 4
  cases b <;>
    exact ⟨P, two_steps (j := 0) (by decide) (by decide) (by decide) (by decide) (by decide),
      two_steps (j := 1) (by decide) (by decide) (by decide) (by decide) (by decide)⟩

theorem theta_crossed (b : Bool) :
    Quartet (theta b) 2 5 3 4 ↔ b = false := by
  constructor
  · cases b
    · exact fun _ => rfl
    rintro ⟨P, h, k⟩
    have pos : P 0 := by
      refine gate h (by decide) ?_
      intro v e hv
      have : v = 0 ∨ v = 3 := by
        fin_cases v <;> first | exact Or.inl rfl | exact Or.inr rfl |
          exact False.elim ((by decide : ¬theta true 2 _) e)
      exact this.resolve_right (fun h => k.start (h ▸ hv))
    have symm : Symmetry (theta true) := fun _ _ e => Or.symm e
    apply False.elim
    refine gate (k.reverse symm) (by decide) ?_ pos
    intro v e hv
    have : v = 0 ∨ v = 5 := by
      fin_cases v <;> first | exact Or.inl rfl | exact Or.inr rfl |
        exact False.elim ((by decide : ¬theta true 4 _) e)
    exact this.resolve_right (fun he => hv (he.symm ▸ h.finish))
  · rintro rfl
    let P := fun x : Fin 6 => x = 0 ∨ x = 2 ∨ x = 5
    exact ⟨P, two_steps (j := 0) (by decide) (by decide) (by decide) (by decide) (by decide),
      two_steps (j := 1) (by decide) (by decide) (by decide) (by decide) (by decide)⟩

end QuartetOracle
