module

public import RTDMosaic.ScanDefs

@[expose] public section

noncomputable section
open Finset

namespace RTDMosaic

variable {A : Type*}

theorem best_le [Fintype A] [Nonempty A] (f : A → ℝ) (a : A) : best f ≤ f a :=
  inf'_le _ (mem_univ a)

theorem best_attains [Fintype A] [Nonempty A] (f : A → ℝ) : ∃ a, best f = f a := by
  obtain ⟨a,_,h⟩ := exists_mem_eq_inf' (univ_nonempty (α := A)) f
  exact ⟨a,h⟩

theorem dataCost_congr (c : ℕ → A → ℝ) (n : ℕ) (z y : ℕ → A)
    (h : ∀ i ≤ n, z i = y i) : dataCost c n z = dataCost c n y := by
  apply sum_congr rfl
  intro i hi
  rw [h i (Nat.le_of_lt_succ (mem_range.mp hi))]

variable [DecidableEq A]

theorem mem_switches (n : ℕ) (z : ℕ → A) (i : ℕ) :
    i ∈ switches n z ↔ (1 ≤ i ∧ i ≤ n) ∧ z (i-1) ≠ z i := by
  simp [switches, mem_Icc]

theorem switches_congr (n : ℕ) (z y : ℕ → A)
    (h : ∀ i ≤ n, z i = y i) : switches n z = switches n y := by
  ext i
  rw [mem_switches, mem_switches]
  by_cases hi : i ≤ n
  · rw [h i hi,h (i-1) (by omega)]
  · simp [hi]

theorem objective_congr (c : ℕ → A → ℝ) (τ : ℝ) (n : ℕ)
    (z y : ℕ → A) (h : ∀ i ≤ n, z i = y i) :
    objective c τ n z = objective c τ n y := by
  rw [objective,objective,dataCost_congr c n z y h, switches_congr n z y h]

theorem switches_succ (n : ℕ) (z : ℕ → A) :
    switches (n+1) z =
      if z n = z (n+1) then switches n z else insert (n+1) (switches n z) := by
  ext i
  by_cases hi : i=n+1
  · subst i
    split <;> simp [mem_switches, *]
  · have h : i ≤ n+1 ↔ i ≤ n := by omega
    split <;> simp [mem_switches, hi,h]

theorem objective_zero (c : ℕ → A → ℝ) (τ : ℝ) (z : ℕ → A) :
    objective c τ 0 z = c 0 (z 0) := by
  simp [objective,dataCost,switches]

theorem objective_succ (c : ℕ → A → ℝ) (τ : ℝ) (n : ℕ) (z : ℕ → A) :
    objective c τ (n+1) z =
      c (n+1) (z (n+1)) + ((if z n = z (n+1) then 0 else τ) + objective c τ n z) := by
  have hn : n+1 ∉ switches n z := by simp [mem_switches]
  rw [objective,objective, switches_succ]
  unfold dataCost
  rw [sum_range_succ]
  split
  · ring
  · rw [card_insert_of_notMem hn, Nat.cast_add, Nat.cast_one]
    ring

theorem constant_cost (c : ℕ → A → ℝ) (τ : ℝ) (n : ℕ) (a : A) :
    objective c τ n (fun _ => a) = dataCost c n (fun _ => a) := by
  simp [objective,switches]

variable [Fintype A] [Nonempty A]

/-- `thm:dp` The state value bounds every history ending in that state. -/
theorem bellman_bound (c : ℕ → A → ℝ) (τ : ℝ) (n : ℕ) (z : ℕ → A) :
    bellman c τ n (z n) ≤ objective c τ n z := by
  induction n with
  | zero => rw [bellman,objective_zero]
  | succ n ih =>
      rw [bellman,objective_succ]
      apply add_le_add_right
      split
      next he =>
        rw [zero_add,←he]
        exact le_trans (min_le_left _ _) ih
      next =>
        exact le_trans (min_le_right _ _) (by
          linarith [best_le (bellman c τ n) (z n)])

/-- `thm:dp` Each state value is attained. -/
theorem bellman_attains (c : ℕ → A → ℝ) (τ : ℝ) (hτ : 0 ≤ τ) (n : ℕ) (a : A) :
    ∃ z : ℕ → A, z n = a ∧ objective c τ n z = bellman c τ n a := by
  induction n generalizing a with
  | zero => exact ⟨fun _ => a, rfl, objective_zero _ _ _⟩
  | succ n ih =>
      have step (b : A) : ∃ z : ℕ → A, z (n+1) = a ∧
          objective c τ (n+1) z = c (n+1) a +
            ((if b = a then 0 else τ) + bellman c τ n b) := by
        obtain ⟨y,hy,hc⟩ := ih b
        let z := Function.update y (n+1) a
        have h : ∀ i ≤ n, z i = y i := by
          intro i hi
          exact Function.update_of_ne (by omega : i ≠ n+1) a y
        have ha : z (n+1) = a := Function.update_self _ _ _
        exact ⟨z,ha,by rw [objective_succ, ha, h n le_rfl, hy,
          objective_congr c τ n z y h,hc]⟩
      simp only [bellman]
      by_cases h : bellman c τ n a ≤ τ + best (bellman c τ n)
      · obtain ⟨z,hz,he⟩ := step a
        exact ⟨z,hz,by simpa [min_eq_left h] using he⟩
      · obtain ⟨b,hb⟩ := best_attains (bellman c τ n)
        have hn : b ≠ a := by
          intro he
          rw [he] at hb
          linarith
        obtain ⟨z,hz,he⟩ := step b
        exact ⟨z,hz,by rw [min_eq_right (le_of_not_ge h), hb, he, ite_eq_right hn]⟩

/-- `thm:dp` The minimum state value is the attained optimum. -/
theorem optimum (c : ℕ → A → ℝ) (τ : ℝ) (hτ : 0 ≤ τ) (n : ℕ) :
    (∀ z : ℕ → A, best (bellman c τ n) ≤ objective c τ n z) ∧
    ∃ z : ℕ → A, objective c τ n z = best (bellman c τ n) := by
  constructor
  · intro z
    exact (best_le _ (z n)).trans (bellman_bound c τ n z)
  · obtain ⟨a,ha⟩ := best_attains (bellman c τ n)
    obtain ⟨z,_,hz⟩ := bellman_attains c τ hτ n a
    exact ⟨z,hz.trans ha.symm⟩

omit [DecidableEq A] in
/-- `thm:dp` A constant history is feasible. -/
theorem gain_nonnegative (c : ℕ → A → ℝ) (τ : ℝ) (hτ : 0 ≤ τ) (n : ℕ) :
    0 ≤ gain c τ n := by
  classical
  obtain ⟨a,ha⟩ := best_attains (fun a => dataCost c n (fun _ => a))
  rw [gain, ha, sub_nonneg, ← constant_cost c τ]
  exact (optimum c τ hτ n).1 _

end RTDMosaic
