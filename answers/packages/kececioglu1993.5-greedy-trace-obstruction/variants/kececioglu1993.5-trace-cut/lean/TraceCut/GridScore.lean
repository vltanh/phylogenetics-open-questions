module

public import TraceCut.GridOrder
public import Mathlib.Tactic.Ring

@[expose] public section
namespace TraceCut

noncomputable section

open Finset

theorem grid_pair_bound {n : ℕ} {T : Ranks n} (h : GridOrdered T) (i j : Fin n) :
    2 * gridCross T i j + (gridL T i + gridR T j) ≤ 4 := by
  have f := h (.a i) (.h i) rfl
  have g := h (.h i) (.x i) rfl
  have l := h (.y j) (.j j) rfl
  have m := h (.j j) (.b j) rfl
  unfold gridCross gridL gridR
  split_ifs <;> omega

theorem grid_totals {n : ℕ} {T : Ranks n} (h : GridOrdered T) :
    2 * gridCount T + n * gridStars T ≤ 4 * n * n ∧ gridCount T ≤ n * n := by
  have f : (∑ i, ∑ j, (2 * gridCross T i j + (gridL T i + gridR T j))) ≤
      ∑ _ : Fin n, ∑ _ : Fin n, (4 : ℕ) :=
    sum_le_sum fun i _ => sum_le_sum fun j _ => grid_pair_bound h i j
  have q : gridCount T ≤ ∑ _ : Fin n, ∑ _ : Fin n, (1 : ℕ) := by
    apply sum_le_sum
    intro i _
    apply sum_le_sum
    intro j _
    simp only [gridCross]
    split <;> omega
  simp only [sum_add_distrib, ← mul_sum, sum_const, card_univ, Fintype.card_fin,
    nsmul_eq_mul,Nat.cast_id] at f
  refine ⟨?_,by simpa using q⟩
  unfold gridCount gridStars
  convert f using 1 <;> ring

theorem schedule_scores (n p w : ℕ) :
    GridOrdered (gridSchedule n) ∧ gridScore p w (gridSchedule n) = 4*n*w := by
  constructor
  · intro u v h
    cases u <;> cases v <;> simp [gridNext] at h
    all_goals subst_vars; simp [gridSchedule]
    omega
  have hh (i j : Fin n) : gridCross (gridSchedule n) i j = 0 := by
    have e : i.val ≠ n+2+j.val := by omega
    simp [gridCross,gridSchedule,e]
  simp [gridScore,gridCount,gridStars,gridL,gridR,gridSchedule,hh]
  ring

theorem alternative_scores (n p w : ℕ) :
    GridOrdered (gridAlternative n) ∧
      gridScore p w (gridAlternative n) = n * (n*p + 2*w) := by
  constructor
  · intro u v h
    cases u <;> cases v <;> simp [gridNext] at h
    all_goals simp [gridAlternative]
  simp [gridScore,gridCount,gridStars,gridL,gridR,gridCross,gridAlternative]
  ring

theorem grid_optimal {n : ℕ} (hn : 0 < n) (p w : ℕ) :
    IsGreatest {r : ℕ | ∃ T : Ranks n, GridOrdered T ∧ gridScore p w T = r}
      (gridOpt n p w) := by
  constructor
  · unfold gridOpt
    rcases le_total (4*n*w) (n*(n*p+2*w)) with e|e
    · rw [max_eq_right e]
      exact ⟨_,alternative_scores n p w⟩
    rw [max_eq_left e]
    exact ⟨_,schedule_scores n p w⟩
  rintro r ⟨T,o,rfl⟩
  obtain ⟨m,b⟩ := grid_totals o
  apply Nat.le_of_mul_le_mul_left _ hn
  unfold gridOpt gridScore
  have q := Nat.mul_le_mul_left w m
  rcases le_total (n*p) (2*w) with small|big
  · apply le_trans _ (Nat.mul_le_mul_left n (le_max_left _ _))
    have e := Nat.mul_le_mul_right (gridCount T) small
    ring_nf at q e ⊢
    omega
  apply le_trans _ (Nat.mul_le_mul_left n (le_max_right _ _))
  obtain ⟨δ,e⟩ := Nat.exists_eq_add_of_le big
  have f := Nat.mul_le_mul_left δ b
  have g := congrArg (fun u => u * gridCount T) e
  have j := congrArg (fun u => u * (n*n)) e
  ring_nf at q f g j ⊢
  omega

end

end TraceCut
