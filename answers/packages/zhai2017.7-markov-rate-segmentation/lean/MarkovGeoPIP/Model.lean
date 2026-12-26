import MarkovGeoPIP.Closure

namespace MarkovGeoPIP

open scoped BigOperators

theorem Model.q_nonneg {C : Type*} [Fintype C] {n : ℕ} (M : Model C n) : 0 ≤ M.q :=
  sub_nonneg.mpr M.rho_le_one

theorem Model.q_lt_one {C : Type*} [Fintype C] {n : ℕ} (M : Model C n) : M.q < 1 := by
  dsimp [Model.q]
  linarith [M.rho_pos]

theorem Model.block_le_one {C : Type*} [Fintype C] {n : ℕ}
    (M : Model C n) (a : C) (i j : Position n) : M.block a i j ≤ 1 := by
  exact (Finset.single_le_sum (fun k _ => M.block_nonneg a i k)
    (Finset.mem_univ j)).trans (M.block_sum_le a i)

theorem Model.empty_bounds {C : Type*} [Fintype C] {n : ℕ}
    (M : Model C n) (a : C) : 0 ≤ M.empty a ∧ M.empty a ≤ 1 := by
  rw [← M.block_diag a (0 : Position n)]
  exact ⟨M.block_nonneg a 0 0, M.block_le_one a 0 0⟩

theorem Model.kernel_contracts {C : Type*} [Fintype C] {n : ℕ} (M : Model C n) :
    IsSubstochastic M.kernel M.q := by
  constructor
  · intro x y
    exact mul_nonneg (mul_nonneg M.q_nonneg (M.block_nonneg _ _ _))
      (M.transition_nonneg _ _)
  · intro x
    calc
      ∑ y, M.kernel x y = M.q * ∑ j, M.block x.2 x.1 j := by
        simp [Model.kernel, Fintype.sum_prod_type, ← Finset.mul_sum, M.transition_sum,
          mul_assoc]
      _ ≤ M.q := by
        simpa using mul_le_mul_of_nonneg_left (M.block_sum_le x.2 x.1) M.q_nonneg

theorem Model.emptyKernel_contracts {C : Type*} [Fintype C] {n : ℕ} (M : Model C n) :
    IsSubstochastic M.emptyKernel M.q := by
  constructor
  · intro a b
    exact mul_nonneg (mul_nonneg M.q_nonneg (M.empty_bounds a).1)
      (M.transition_nonneg a b)
  · intro a
    calc
      ∑ b, M.emptyKernel a b = M.q * M.empty a := by
        simp [Model.emptyKernel, ← Finset.mul_sum, M.transition_sum]
      _ ≤ M.q := by
        simpa using mul_le_mul_of_nonneg_left (M.empty_bounds a).2 M.q_nonneg

theorem Model.history_series_summable {C : Type*} [Fintype C] {n : ℕ}
    (M : Model C n) (x : State C n) :
    Summable (fun r => ∑ w : Words (State C n) r, wordValue M.kernel M.terminal r x w) := by
  simpa only [← iterate_word_sum] using
    iterate_summable M.kernel M.q M.kernel_contracts M.q_nonneg M.q_lt_one M.terminal x

theorem Model.suffix_is_history_sum {C : Type*} [Fintype C] {n : ℕ}
    (M : Model C n) (x : State C n) :
    M.suffix x = ∑' r : ℕ,
      ∑ w : Words (State C n) r, wordValue M.kernel M.terminal r x w := by
  simp only [Model.suffix, close, iterate_word_sum]

theorem Model.suffix_equation {C : Type*} [Fintype C] {n : ℕ} (M : Model C n) :
    M.suffix = M.terminal + applyKernel M.kernel M.suffix :=
  close_equation M.kernel M.q M.kernel_contracts M.q_nonneg M.q_lt_one M.terminal

theorem sum_upper_split {n : ℕ} (i : Position n) (f : Position n → ℝ)
    (hf : ∀ j, j < i → f j = 0) :
    ∑ j, f j = f i + ∑ j, if i < j then f j else 0 := by
  classical
  calc
    ∑ j, f j = ∑ j, ((if j = i then f i else 0) + (if i < j then f j else 0)) := by
      apply Finset.sum_congr rfl
      intro j _
      rcases lt_trichotomy j i with hji | rfl | hij
      · simp [hf j hji, ne_of_lt hji, not_lt_of_ge hji.le]
      · simp
      · simp [ne_of_gt hij, hij]
    _ = f i + ∑ j, if i < j then f j else 0 := by simp [Finset.sum_add_distrib]

theorem Model.kernel_split {C : Type*} [Fintype C] {n : ℕ}
    (M : Model C n) (f : State C n → ℝ) (i : Position n) (a : C) :
    applyKernel M.kernel f (i, a) =
      applyKernel M.emptyKernel (fun b => f (i, b)) a +
      ∑ j : Position n, if i < j then
        M.q * M.block a i j * applyKernel M.transition (fun b => f (j, b)) a else 0 := by
  classical
  have hsplit := sum_upper_split i
    (fun j => M.q * M.block a i j * applyKernel M.transition (fun b => f (j, b)) a)
    (by intro j hj; simp [M.block_lower a i j hj])
  calc
    applyKernel M.kernel f (i, a) =
        ∑ j : Position n,
          M.q * M.block a i j * applyKernel M.transition (fun b => f (j, b)) a := by
      simp [applyKernel, Model.kernel, Fintype.sum_prod_type, Finset.mul_sum, mul_assoc]
    _ = _ := by
      rw [hsplit, M.block_diag]
      simp [applyKernel, Model.emptyKernel, Finset.mul_sum, mul_assoc]

theorem Model.elimination_iff {C : Type*} [Fintype C] {n : ℕ}
    (M : Model C n) (f : State C n → ℝ) :
    f = M.terminal + applyKernel M.kernel f ↔
      ∀ i : Position n, (fun a => f (i, a)) = close M.emptyKernel (M.visibleRhs f i) := by
  constructor
  · intro hf i
    apply close_unique M.emptyKernel M.q M.emptyKernel_contracts M.q_nonneg M.q_lt_one
    funext a
    have h := congrFun hf (i, a)
    simp only [Pi.add_apply] at h ⊢
    rw [M.kernel_split] at h
    simpa [Model.visibleRhs, add_assoc, add_comm, add_left_comm] using h
  · intro hf
    funext x
    rcases x with ⟨i, a⟩
    have h := congrFun (close_equation M.emptyKernel M.q M.emptyKernel_contracts
      M.q_nonneg M.q_lt_one (M.visibleRhs f i)) a
    rw [← hf i] at h
    simp only [Pi.add_apply] at h ⊢
    rw [M.kernel_split]
    simpa [Model.visibleRhs, add_assoc, add_comm, add_left_comm] using h

theorem Model.suffix_recurrence {C : Type*} [Fintype C] {n : ℕ} (M : Model C n)
    (i : Position n) :
    (fun a => M.suffix (i, a)) = close M.emptyKernel (M.visibleRhs M.suffix i) := by
  exact (M.elimination_iff M.suffix).mp M.suffix_equation i

theorem Model.recurrence_unique {C : Type*} [Fintype C] {n : ℕ}
    (M : Model C n) (f : State C n → ℝ)
    (hf : ∀ i : Position n, (fun a => f (i, a)) = close M.emptyKernel (M.visibleRhs f i)) :
    f = M.suffix := by
  exact close_unique M.kernel M.q M.kernel_contracts M.q_nonneg M.q_lt_one
    M.terminal f ((M.elimination_iff f).mpr hf)

theorem Model.finite_matrix_recurrence {C : Type*} [Fintype C] [DecidableEq C] {n : ℕ}
    (M : Model C n) (i : Position n) :
    (fun a => M.suffix (i, a)) =
      applyKernel (resolvent M.emptyKernel) (M.visibleRhs M.suffix i) := by
  rw [resolvent_apply M.emptyKernel M.q M.emptyKernel_contracts M.q_nonneg M.q_lt_one]
  exact M.suffix_recurrence i

theorem Model.final_position {C : Type*} [Fintype C] {n : ℕ} (M : Model C n) :
    (fun a => M.suffix (Fin.last n, a)) =
      close M.emptyKernel (fun a => M.rho * M.empty a) := by
  rw [M.suffix_recurrence]
  congr 1
  funext a
  have hl : ∀ j : Position n, ¬ Fin.last n < j := fun j => not_lt_of_ge (Fin.le_last j)
  simp [Model.visibleRhs, Model.terminal, M.block_diag, hl]

theorem Model.rho_one {C : Type*} [Fintype C] {n : ℕ} (M : Model C n)
    (hr : M.rho = 1) (alpha : C → ℝ) :
    M.likelihood alpha = ∑ a, alpha a * M.block a 0 (Fin.last n) := by
  have hq : M.q = 0 := by simp [Model.q, hr]
  have hs : M.suffix = M.terminal := by
    funext x
    simpa [Pi.add_apply, applyKernel, Model.kernel, hq] using congrFun M.suffix_equation x
  simp [Model.likelihood, hs, Model.terminal, hr]

end MarkovGeoPIP
