import ReversibleGradME.Defs

noncomputable section
open scoped BigOperators

namespace ReversibleGradME

variable {I : Type*} [Fintype I] [DecidableEq I]

theorem scale_bounds (w : I → ℝ) (hw : Stochastic w) (i j : I) :
    (1 : ℝ) / 2 ≤ scale w i j ∧ scale w i j ≤ 1 := by
  by_cases hij : i = j
  · subst j
    norm_num [scale]
  · have hs : (∑ x ∈ ({i, j} : Finset I), w x) ≤ ∑ x, w x := by
      exact Finset.sum_le_sum_of_subset_of_nonneg
        (by simp) (fun x _ _ => hw.1 x)
    have hp : w i + w j ≤ 1 := by simpa [hij, hw.2] using hs
    simp only [scale, if_neg hij]
    constructor <;> linarith [hw.1 i, hw.1 j]

theorem unstage_stage (w : I → ℝ) (X : Mat I)
    (hw : ∀ i j, scale w i j ≠ 0) :
    unstage w (stage w X) = X := by
  funext i j
  simp only [unstage, stage]
  field_simp [hw i j]

theorem stochastic_recovery (w : I → ℝ) (X : Mat I)
    (hw : Stochastic w) : unstage w (stage w X) = X := by
  apply unstage_stage
  intro i j
  have h := (scale_bounds w hw i j).1
  linarith

theorem valid_reversible (k : ℕ) (p : Params k) (hp : Valid k p) :
    Reversible k p := by
  induction k generalizing p with
  | zero => trivial
  | succ k ih =>
      refine ⟨ih p.1 hp.1, ?_⟩
      intro i j
      have h := (scale_bounds p.2 hp.2 i j).1
      linarith

theorem stage_diagonal (w : I → ℝ) (X : Mat I)
    (hX : ∀ i, X i i = 0) : ∀ a, stage w X a a = 0 := by
  intro a
  cases a with
  | none => rfl
  | some i => simp [stage, scale, hX]

theorem stage_symmetric (w : I → ℝ) (X : Mat I)
    (hX : ∀ i j, X i j = X j i) :
    ∀ a b, stage w X a b = stage w X b a := by
  intro a b
  cases a with
  | none => cases b <;> rfl
  | some i =>
      cases b with
      | none => rfl
      | some j =>
          change scale w i j * X i j = scale w j i * X j i
          rw [hX i j]
          congr 1
          simp [scale, eq_comm, add_comm]

theorem eval_diagonal (c : ℝ) (k : ℕ) (p : Params k) :
    ∀ i, eval c k p i i = 0 := by
  induction k generalizing p with
  | zero => intro i; simp [eval]
  | succ k ih => exact stage_diagonal p.2 (eval c k p.1) (ih p.1)

theorem eval_symmetric (c : ℝ) (k : ℕ) (p : Params k) :
    ∀ i j, eval c k p i j = eval c k p j i := by
  induction k generalizing p with
  | zero => intro i j; simp [eval, eq_comm]
  | succ k ih => exact stage_symmetric p.2 (eval c k p.1) (ih p.1)

/- Compression of the directed-matrix adjoint to one adjoint per pair. -/
theorem compressed_state_adjoint (w : I → ℝ) (Z : Mat (Option I))
    (i j : I) (hij : i ≠ j) :
    pullState w Z i j + pullState w Z j i =
      (1 - (w i + w j) / 2) *
        (Z (some i) (some j) + Z (some j) (some i)) +
      (freshAdj Z i * w j + freshAdj Z j * w i) / 2 := by
  simp only [pullState, scale, if_neg hij, if_neg (Ne.symm hij)]
  ring

end ReversibleGradME
