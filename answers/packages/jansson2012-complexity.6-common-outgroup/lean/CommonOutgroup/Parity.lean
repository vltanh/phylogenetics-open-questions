module

public import CommonOutgroup.Base

@[expose] public section
namespace CommonOutgroup

variable {V : Type*} [Fintype V] [LinearOrder V]

omit [Fintype V] in
theorem option_lt_or_gt {x y : Option V} (hne : x ≠ y) : x < y ∨ y < x := by
  cases x <;> cases y
  · exact False.elim (hne rfl)
  · exact Or.inl Option.none_lt_some
  · exact Or.inr Option.none_lt_some
  · simpa using lt_or_gt_of_ne (fun he => hne (congrArg some he))

omit [Fintype V] in
theorem option_lt_asymm {x y : Option V} (h : x < y) : ¬ y < x := by
  cases x <;> cases y <;> simp_all [Option.some_lt_some, lt_asymm]

theorem card_eq_twice_half {A : Type*} [Fintype A] (P : A → Prop)
    [DecidablePred P] (e : {a : A // P a} ≃ {a : A // ¬ P a}) :
    Fintype.card A = 2 * Fintype.card {a : A // P a} := by
  have h := Fintype.card_subtype_compl P
  have he := Fintype.card_congr e
  have hle := Fintype.card_subtype_le P
  omega

theorem oriented_score_twice_sorted (H : Hierarchy V) :
    orientedScore H = 2 * sortedScore H := by
  classical
  let P : Displayed H → Prop := fun t => t.1.1 < t.1.2.1
  let swap : Displayed H → Displayed H := fun t =>
    ⟨(t.1.2.1, t.1.1, t.1.2.2), Ne.symm t.2.1, displays_symm t.2.2⟩
  let e : {t : Displayed H // P t} ≃ {t : Displayed H // ¬ P t} :=
    { toFun := fun t => ⟨swap t.1, option_lt_asymm t.2⟩
      invFun := fun t => ⟨swap t.1, (option_lt_or_gt t.1.2.1).resolve_left t.2⟩
      left_inv := by
        intro t
        apply Subtype.ext
        apply Subtype.ext
        rfl
      right_inv := by
        intro t
        apply Subtype.ext
        apply Subtype.ext
        rfl }
  exact card_eq_twice_half P e

theorem score_eq_sorted (H : Hierarchy V) : score H = sortedScore H := by
  rw [score, oriented_score_twice_sorted]
  simp

theorem oriented_input_twice_sorted (G : SimpleGraph V) :
    orientedInputSize G = 2 * sortedInputSize G := by
  classical
  let A := {p : V × V // G.Adj p.1 p.2}
  let P : A → Prop := fun p => p.1.1 < p.1.2
  let swap : A → A := fun p => ⟨(p.1.2, p.1.1), G.adj_symm p.2⟩
  let e : {p : A // P p} ≃ {p : A // ¬ P p} :=
    { toFun := fun p => ⟨swap p.1, not_lt_of_ge p.2.le⟩
      invFun := fun p => ⟨swap p.1,
        (lt_or_gt_of_ne (G.ne_of_adj p.1.2)).resolve_left p.2⟩
      left_inv := by
        intro p
        apply Subtype.ext
        apply Subtype.ext
        rfl
      right_inv := by
        intro p
        apply Subtype.ext
        apply Subtype.ext
        rfl }
  exact card_eq_twice_half P e

theorem input_size_eq_sorted (G : SimpleGraph V) : inputSize G = sortedInputSize G := by
  rw [inputSize, oriented_input_twice_sorted]
  simp

end CommonOutgroup
