module

public import BiconvexInput.SwitchDefs

@[expose] public section
namespace BiconvexInput

theorem labels_injective {n : ℕ} :
    Function.Injective (@twinLabel n) ∧ Function.Injective (@rowLabel n) := by
  have inj : Function.Injective (@twinLabel n) := by
    rintro ⟨i,s⟩ ⟨j,t⟩ e
    cases s <;> cases t <;> simp [twinLabel,Fin.ext_iff] at e ⊢ <;> omega
  refine ⟨inj,?_⟩
  intro x y h
  cases x <;> cases y <;> simp [rowLabel] at h ⊢
  exact inj h

private lemma precedes {n : ℕ} (x y : Twin n) (h : x.1 < y.1) : twinLabel x < twinLabel y := by
  rcases x with ⟨i,a⟩
  rcases y with ⟨j,b⟩
  change i < j at h
  cases a <;> cases b <;> simp [twinLabel] <;> omega

private lemma turn_turn (a b : Bool) : turn (turn a b) b = a := by
  cases b <;> simp [turn]

theorem row_neighbors {p q : ℕ} (F : Fin p × Fin q → Bool) (x : Twin p) :
    (∀ y, twinGraph F (some x) y ↔ ∃ j, switchRow F x j = y) ∧
      StrictMono (fun j => twinLabel (switchRow F x j)) := by
  constructor
  · rintro ⟨j,t⟩
    simp [twinGraph,switchRow,eq_comm]
  · intro i j h
    exact precedes _ _ h

theorem col_neighbors {p q : ℕ} (F : Fin p × Fin q → Bool) (y : Twin q) :
    switchCol F y none = none ∧ (∀ x, twinGraph F x y ↔ ∃ i, switchCol F y i = x) ∧
      StrictMono (fun i => rowLabel (switchCol F y (some i))) ∧
      ∀ i, 0 < rowLabel (switchCol F y (some i)) := by
  refine ⟨rfl,?_,?_,?_⟩
  · intro v
    cases v with
    | none => exact iff_of_true trivial ⟨none,rfl⟩
    | some x =>
      constructor
      · intro h
        refine ⟨some x.1,?_⟩
        simp only [twinGraph] at h
        simp only [switchCol,h,Option.some.injEq]
        exact Prod.ext rfl (by simp [turn_turn])
      · rintro (⟨_|i,h⟩)
        · cases h
        · obtain rfl := Option.some.inj h
          simp [twinGraph,turn_turn]
  · intro i j h
    exact Nat.add_lt_add_right (precedes (i,_) (j,_) h) _
  · intro i
    simp [switchCol,rowLabel]

theorem list_degrees {p q : ℕ} (F : Fin p × Fin q → Bool) :
    (∀ x : Twin p, Nat.card {y // twinGraph F (some x) y} = q) ∧
    (∀ y : Twin q, Nat.card {x // twinGraph F x y} = p+1) ∧
    Nat.card {y // twinGraph F none y} = 2*q := by
  classical
  refine ⟨?_,?_,?_⟩
  · intro x
    let e : Fin q ≃ {y // twinGraph F (some x) y} :=
      ⟨fun j => ⟨switchRow F x j,rfl⟩, fun y => y.val.1,
        fun _ => rfl,fun y => Subtype.ext (Prod.ext rfl y.property.symm)⟩
    simpa using (Nat.card_congr e).symm
  · intro y
    have h := (col_neighbors F y).2.1
    let e : Option (Fin p) ≃ {x // twinGraph F x y} :=
      ⟨fun i => ⟨switchCol F y i,(h _).mpr ⟨i,rfl⟩⟩, fun x => x.val.map Prod.fst,
        by intro i; cases i <;> rfl,by
          rintro ⟨x,hx⟩
          obtain ⟨i,rfl⟩ := (h x).mp hx
          cases i <;> rfl⟩
    simpa using (Nat.card_congr e).symm
  · simp [twinGraph,Twin,mul_comm]

theorem twin_connected {p q : ℕ} (F : Fin p × Fin q → Bool) (hq : 0 < q) :
    Connected (twinGraph F) := by
  let root : Option (Twin p) ⊕ Twin q := .inl none
  have toRoot (u : Option (Twin p) ⊕ Twin q) : Walk (twinGraph F) u root := by
    cases u with
    | inl x =>
      cases x with
      | none => exact .refl _
      | some x =>
        let y := switchRow F x ⟨0,hq⟩
        exact .step (b := .inr y) (.step (.refl _) rfl) trivial
    | inr y => exact .step (.refl _) trivial
  intro x v
  cases v with
  | inl z =>
    cases z with
    | none => exact toRoot x
    | some z =>
      let y := switchRow F z ⟨0,hq⟩
      exact .step (b := .inr y) (.step (toRoot x) trivial) rfl
  | inr y => exact .step (toRoot x) trivial

end BiconvexInput
