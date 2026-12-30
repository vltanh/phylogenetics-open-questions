module

public import QuartetOracle.Reach

@[expose] public section

namespace QuartetOracle

variable {V : Type} (E : Graph V) (p q : V)

private theorem neighbors_reach (P : V → Prop) {x y : V}
    (hx : x = p ∨ x = q) (hy : y = p ∨ y = q) (hPx : P x) (hPy : P y) :
    Reach (Suppressed E p q) P x y := by
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
  · exact .refl hPx
  · exact Reach.edge hPx (Or.inr (Or.inl ⟨rfl, rfl⟩)) hPy
  · exact Reach.edge hPx (Or.inr (Or.inr ⟨rfl, rfl⟩)) hPy
  · exact .refl hPx

private theorem eliminate_trans (P : V → Prop) {x y z : Option V}
    (h : EliminateForm E p q P x y) (h' : EliminateForm E p q P y z) :
    EliminateForm E p q P x z := by
  cases x with
  | none =>
      cases y with
      | none => exact h'
      | some y =>
          cases z with
          | none => trivial
          | some z =>
              rcases h with ⟨u, hu, hpath⟩
              exact ⟨u, hu, hpath.trans h'⟩
  | some x =>
      cases y with
      | none =>
          cases z with
          | none => exact h
          | some z =>
              rcases h with ⟨u, hu, hxu⟩
              rcases h' with ⟨v, hv, hvz⟩
              exact (hxu.trans (neighbors_reach E p q P hu hv hxu.finish hvz.start)).trans hvz
      | some y =>
          cases z with
          | none =>
              rcases h' with ⟨u, hu, hyu⟩
              exact ⟨u, hu, h.trans hyu⟩
          | some z => exact h.trans h'

private theorem eliminate_edge (P : Option V → Prop) {x y : Option V}
    (hx : P x) (he : Subdivided E p q x y) (hy : P y) :
    EliminateForm E p q (fun x => P (some x)) x y := by
  cases x with
  | none =>
      cases y with
      | none => trivial
      | some y => exact ⟨y, he, .refl hy⟩
  | some x =>
      cases y with
      | none => exact ⟨x, he, .refl hx⟩
      | some y => exact Reach.edge hx (Or.inl he) hy

theorem reach_suppress (P : Option V → Prop) (a b : V)
    (h : Reach (Subdivided E p q) P (some a) (some b)) :
    Reach (Suppressed E p q) (fun x => P (some x)) a b := by
  have all : ∀ {x y}, Reach (Subdivided E p q) P x y →
      EliminateForm E p q (fun x => P (some x)) x y := by
    have eliminate_refl (u : Option V) (hu : P u) :
        EliminateForm E p q (fun x => P (some x)) u u := by
      cases u with
      | none => trivial
      | some u => exact .refl hu
    intro x y hxy
    induction hxy with
    | refl hx => exact eliminate_refl _ hx
    | tail h he hy ih =>
        exact eliminate_trans E p q _ ih (eliminate_edge E p q P h.finish he hy)
  exact all h

/-- Color the eliminated vertex with the color of `p`.  A shortcut edge can
only be used monochromatically, so both paths lift with this *same* coloring. -/
theorem reach_unsuppress (P : V → Prop) (a b : V)
    (h : Reach (Suppressed E p q) P a b) :
    Reach (Subdivided E p q) (fun x => P (x.getD p)) (some a) (some b) := by
  induction h with
  | refl hx => exact .refl hx
  | @tail y z h he hz ih =>
      rcases he with he | ⟨hy, heq⟩ | ⟨hy, heq⟩
      · exact .tail ih he hz
      · subst y
        subst z
        have first : Subdivided E p q (some p) none := Or.inl rfl
        have second : Subdivided E p q none (some q) := Or.inr rfl
        exact .tail (.tail ih first h.finish) second hz
      · subst y
        subst z
        have first : Subdivided E p q (some q) none := Or.inr rfl
        have second : Subdivided E p q none (some p) := Or.inl rfl
        exact .tail (.tail ih first hz) second hz

/-- No symmetry, finiteness, terminal-distinctness, or absent old `p-q` edge
assumption is needed. Parallel edges may safely be merged. -/
theorem quartet_suppress (a b c d : V) :
    Quartet (Subdivided E p q) (some a) (some b) (some c) (some d) ↔
      Quartet (Suppressed E p q) a b c d := by
  constructor
  · rintro ⟨P, h, h'⟩
    exact ⟨fun x => P (some x), reach_suppress E p q P a b h,
      reach_suppress E p q (fun x => ¬ P x) c d h'⟩
  · rintro ⟨P, h, h'⟩
    exact ⟨fun x => P (x.getD p), reach_unsuppress E p q P a b h,
      reach_unsuppress E p q (fun x => ¬ P x) c d h'⟩

end QuartetOracle
