module
public import LocationMetric.Passes
import Mathlib.Tactic
@[expose] public noncomputable section
namespace LocationMetric
open Finset
open scoped ENNReal NNReal

variable {α : Type}

theorem Route.trans {P : Scores α} {x y z : List α} {u v : ℝ≥0∞}
    (a : Route P x y u) (b : Route P y z v) : Route P x z (u+v) := by
  induction a with
  | stop => simpa using b
  | next _ ih =>
    rw [add_assoc]
    exact .next (ih b)

theorem directed_le (P : Scores α) : directed P ≤ P := by
  intro x y
  have h : Route P x y (P x y + 0) := .next (.stop y)
  rw [add_zero] at h
  exact sInf_le h

theorem directed_diag (P : Scores α) (x : List α) : directed P x x = 0 :=
  nonpos_iff_eq_zero.mp (sInf_le (Route.stop x))

theorem directed_triangle (P : Scores α) : Triangle (directed P) := by
  intro x y z
  unfold directed
  rw [ENNReal.sInf_add]
  apply le_iInf
  intro u
  apply le_iInf
  intro a
  rw [ENNReal.add_sInf]
  apply le_iInf
  intro v
  apply le_iInf
  intro b
  exact sInf_le (Route.trans a b)

theorem greatest (P D : Scores α) (diag : ∀ x, D x x = 0)
    (tri : Triangle D) (bound : D ≤ P) : D ≤ directed P := by
  intro x y
  apply le_sInf
  intro w h
  change Route P x y w at h
  induction h with
  | stop x => exact (diag x).le
  | @next x y z w _ ih =>
    exact (tri x y z).trans (add_le_add (bound x y) ih)

theorem fixed (P : Scores α) (diag : ∀ x, P x x = 0) :
    directed P = P ↔ Triangle P := by
  constructor
  · intro h
    exact h ▸ directed_triangle P
  · intro tri
    exact le_antisymm (directed_le P) (greatest P P diag tri le_rfl)

theorem preserves (P : Scores α) (h : IsFiniteMetric P) : waterman P = P := by
  have eq := (fixed P (fun x => (h.2.1 x x).mpr rfl)).mpr h.2.2.2
  funext x y
  rw [waterman,eq,h.2.2.1 y x,max_self]

theorem machine_metric (P : Scores α)
    (reach : ∀ x y, ∃ w, Route P x y w ∧ w ≠ ⊤)
    (floor : ∀ x, ∃ e, 0 < e ∧ ∀ y, x ≠ y → e ≤ P x y) :
    IsFiniteMetric (waterman P) := by
  have finite (x y) : directed P x y ≠ ⊤ := by
    obtain ⟨v,hv,lt⟩ := reach x y
    exact ne_of_lt ((sInf_le hv : directed P x y ≤ v).trans_lt (lt_top_iff_ne_top.mpr lt))
  have sep (x y) (ne : x ≠ y) : 0 < directed P x y := by
    obtain ⟨e,pos,low⟩ := floor x
    apply pos.trans_le
    apply le_sInf
    intro v h
    change Route P x y v at h
    induction h with
    | stop => contradiction
    | @next x y z v _ ih =>
      by_cases eq : x = y
      · subst y
        exact le_add_left (ih ne low)
      · exact le_add_right (low y eq)
  refine ⟨?_,?_,?_,?_⟩
  · intro x y
    exact ne_of_lt (max_lt (lt_top_iff_ne_top.mpr (finite x y))
      (lt_top_iff_ne_top.mpr (finite y x)))
  · intro x y
    constructor
    · intro h
      by_contra ne
      exact ne_of_gt ((sep x y ne).trans_le (le_max_left _ (directed P y x))) h
    · rintro rfl
      simp [waterman,directed_diag]
  · intro x y
    exact max_comm _ _
  · intro x y z
    apply max_le
    · exact (directed_triangle P x y z).trans
        (add_le_add (le_max_left _ _) (le_max_left _ _))
    · rw [add_comm]
      exact (directed_triangle P z y x).trans
        (add_le_add (le_max_right _ _) (le_max_right _ _))

end LocationMetric
