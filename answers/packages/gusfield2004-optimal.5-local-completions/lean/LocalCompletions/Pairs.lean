module

public import LocalCompletions.Defs

set_option autoImplicit false

@[expose] public section

open LocalCompletionsChallenge

namespace LocalCompletions

variable {R C T D : Type*}

theorem required_inj : Function.Injective required := by
  intro i j
  fin_cases i <;> fin_cases j <;> decide

theorem matching_characterizes_possible_conflict
    (U : Partial R C) (i j : C) (hne : i ≠ j) :
    PossibleConflict U i j ↔
      ∃ witness : Fin 3 → R, Function.Injective witness ∧
        ∀ k, Allows (U (witness k) i) (required k).1 ∧
          Allows (U (witness k) j) (required k).2 := by
  classical
  constructor
  · rintro ⟨X, hX, h⟩
    choose w hw using h
    refine ⟨w, fun a b hab => required_inj ?_, fun k => ?_⟩
    · rw [← hw, hab, hw]
    · rw [← hw]
      exact ⟨hX _ _, hX _ _⟩
  · rintro ⟨w, hinj, hw⟩
    let base : Complete R C := fun r c => (U r c).getD false
    let entry : Fin 3 → C → Bool := fun a c =>
      if c = i then (required a).1 else if c = j then (required a).2 else base (w a) c
    let X : Complete R C := Function.extend w entry base
    have he (k) : X (w k) = entry k := hinj.extend_apply _ _ k
    have hb (r c) : Allows (U r c) (base r c) := by
      intro b h
      simp [base, h]
    refine ⟨X, ?_, fun k => ⟨w k, ?_⟩⟩
    · intro r c
      by_cases hr : ∃ k, w k = r
      · obtain ⟨k, rfl⟩ := hr
        rw [he]
        by_cases hi : c = i
        · subst c
          simpa [entry] using (hw k).1
        by_cases hj : c = j
        · subst c
          simpa [entry, hi] using (hw k).2
        simpa [entry, hi, hj] using hb (w k) c
      · simp only [X, Function.extend, dite_eq_right hr]
        exact hb r c
    · simp [he, entry, hne.symm]

def addRoot (X : Complete R C) : Complete (Option R) C
  | none, _ => false
  | some r, i => X r i

def Four {A : Type*} (P Q : A → Prop) : Prop :=
  (∃ r, P r ∧ Q r) ∧ (∃ r, P r ∧ ¬ Q r) ∧
  (∃ r, ¬ P r ∧ Q r) ∧ (∃ r, ¬ P r ∧ ¬ Q r)

theorem four_bits {A : Type*} (p q : A → Bool) (a b : Bool) :
    Four (fun r => p r = a) (fun r => q r = b) ↔
    ∀ x y, ∃ r, (p r, q r) = (x, y) := by
  have eqc : ∀ x y z : Bool, x ≠ z → y ≠ z → x = y := by decide
  have eqn : ∀ x y : Bool, x = (!y) ↔ x ≠ y := by decide
  constructor
  · intro h x y
    simp only [Four, Prod.mk.injEq] at *
    rcases h with ⟨⟨r, hr, hr'⟩, ⟨s, hs, hs'⟩, ⟨t, ht, ht'⟩, ⟨u, hu, hu'⟩⟩
    by_cases hx : x = a <;> by_cases hy : y = b
    · exact ⟨r, by grind⟩
    · exact ⟨s, hs.trans hx.symm, eqc _ _ _ hs' hy⟩
    · exact ⟨t, eqc _ _ _ ht hx, ht'.trans hy.symm⟩
    · exact ⟨u, eqc _ _ _ hu hx, eqc _ _ _ hu' hy⟩
  · intro h
    obtain ⟨r, hr⟩ := h a b
    obtain ⟨s, hs⟩ := h a (!b)
    obtain ⟨t, ht⟩ := h (!a) b
    obtain ⟨u, hu⟩ := h (!a) (!b)
    exact ⟨⟨r, by simpa using hr⟩, ⟨s, by simpa only [Prod.mk.injEq, eqn] using hs⟩,
      ⟨t, by simpa only [Prod.mk.injEq, eqn] using ht⟩, ⟨u, by simpa only [Prod.mk.injEq, eqn] using hu⟩⟩

theorem all_pairs {X : Complete R C} {i j : C} :
    Conflict X i j ↔ ∀ x y, ∃ r, (addRoot X r i, addRoot X r j) = (x,y) := by
  constructor
  · intro h x y
    cases x <;> cases y
    · exact ⟨none, rfl⟩
    · obtain ⟨r, hr⟩ := h 0
      exact ⟨some r, hr⟩
    · obtain ⟨r, hr⟩ := h 1
      exact ⟨some r, hr⟩
    · obtain ⟨r, hr⟩ := h 2
      exact ⟨some r, hr⟩
  · intro h k
    obtain ⟨r, hr⟩ := h (required k).1 (required k).2
    cases r with
    | none => fin_cases k <;> simp [addRoot, required] at hr
    | some r => exact ⟨r, hr⟩

theorem flipEdge {X : Complete R C} {i j : C} (h : Conflict X i j) : Conflict X j i := by
  rw [all_pairs] at *
  intro x y
  obtain ⟨r, hr⟩ := h y x
  exact ⟨r, congrArg Prod.swap hr⟩

theorem distinct {X : Complete R C} {i j : C} (h : Conflict X i j) : i ≠ j := by
  rintro rfl
  obtain ⟨r, hr⟩ := h 0
  simp [required] at hr

end LocalCompletions
