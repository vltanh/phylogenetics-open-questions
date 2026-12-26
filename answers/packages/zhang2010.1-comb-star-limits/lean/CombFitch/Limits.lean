import CombFitch.Bounds

namespace CombFitch

theorem tendsZero_zero : TendsZero (fun _ : ℕ => (0 : ℝ)) := by
  intro ε hε
  exact ⟨0, by intro n hn; simpa using hε⟩

theorem tendsZero_eventual_eq {f g : ℕ → ℝ} (hf : TendsZero f)
    (he : ∃ N, ∀ n ≥ N, g n = f n) : TendsZero g := by
  intro ε hε
  obtain ⟨N₁, h₁⟩ := hf ε hε
  obtain ⟨N₂, h₂⟩ := he
  refine ⟨max N₁ N₂, ?_⟩
  intro n hn
  rw [h₂ n (le_trans (le_max_right _ _) hn)]
  exact h₁ n (le_trans (le_max_left _ _) hn)

theorem tendsZero_add {f g : ℕ → ℝ} (hf : TendsZero f) (hg : TendsZero g) :
    TendsZero (fun n => f n + g n) := by
  intro ε hε
  obtain ⟨N₁, h₁⟩ := hf (ε / 2) (by positivity)
  obtain ⟨N₂, h₂⟩ := hg (ε / 2) (by positivity)
  refine ⟨max N₁ N₂, ?_⟩
  intro n hn
  have hfn := h₁ n (le_trans (le_max_left _ _) hn)
  have hgn := h₂ n (le_trans (le_max_right _ _) hn)
  have ht := abs_add_le (f n) (g n)
  linarith

theorem tendsZero_scale {f : ℕ → ℝ} (hf : TendsZero f) (c : ℝ) :
    TendsZero (fun n => c * f n) := by
  intro ε hε
  have hc : 0 < |c| + 1 := by positivity
  obtain ⟨N, hN⟩ := hf (ε / (|c| + 1)) (div_pos hε hc)
  refine ⟨N, ?_⟩
  intro n hn
  have hh : |f n| * (|c| + 1) < ε := (lt_div_iff₀ hc).mp (hN n hn)
  rw [abs_mul]
  nlinarith [abs_nonneg (f n)]

theorem tendsZero_nonneg_sandwich {f g : ℕ → ℝ} (hf0 : ∀ n, 0 ≤ f n)
    (hfg : ∀ n, f n ≤ g n) (hg : TendsZero g) : TendsZero f := by
  intro ε hε
  obtain ⟨N, hN⟩ := hg ε hε
  refine ⟨N, ?_⟩
  intro n hn
  rw [abs_of_nonneg (hf0 n)]
  exact lt_of_le_of_lt (le_trans (hfg n) (le_abs_self (g n))) (hN n hn)

/-- Elementary Archimedean proof of the geometric tail estimate, avoiding any
unstated interchange of two limits. -/
theorem quarter_power_small (ε : ℝ) (hε : 0 < ε) :
    ∃ m : ℕ, (1 / 4 : ℝ) ^ m < ε := by
  have hb : ∀ m : ℕ, (1 / 4 : ℝ) ^ m * ((m : ℝ) + 1) ≤ 1 := by
    intro m
    induction m with
    | zero => norm_num
    | succ m ih =>
        have hp : 0 ≤ (1 / 4 : ℝ) ^ m := by positivity
        have hn : 0 ≤ (m : ℝ) := by positivity
        simp only [pow_succ, Nat.cast_add, Nat.cast_one]
        nlinarith [mul_nonneg hp hn]
  obtain ⟨m, hm⟩ := exists_nat_gt (1 / ε)
  have hm1 : 1 < (m : ℝ) * ε := (div_lt_iff₀ hε).mp hm
  have hp := hb m
  have hn : 0 ≤ (m : ℝ) := by positivity
  refine ⟨m, ?_⟩
  by_contra hnot
  have he : ε ≤ (1 / 4 : ℝ) ^ m := le_of_not_gt hnot
  have hh := mul_le_mul_of_nonneg_right he (show 0 ≤ (m : ℝ) + 1 by positivity)
  nlinarith

theorem prefix_tendsZero (s : ℕ → List ℝ)
    (hs : ∀ j : ℕ, TendsZero (fun n => coord (s n) j ^ 2)) (j m : ℕ) :
    TendsZero (fun n => prefixEnergy (s n) j m) := by
  induction m generalizing j with
  | zero => exact tendsZero_zero
  | succ m ih =>
      have hp := tendsZero_add (hs j) (tendsZero_scale (ih (j + 1)) (1 / 4))
      simpa only [prefixEnergy, div_eq_mul_inv, one_div, mul_comm, one_mul, mul_one] using hp

/-- Complete saturation criterion, valid for arbitrary finite correlation rows.
Missing entries are one, so this single condition also forces row lengths to grow. -/
theorem saturation_iff (s : ℕ → List ℝ) (hv : ∀ n, Valid (s n)) :
    Saturates s ↔ ∀ j : ℕ, TendsZero (fun n => coord (s n) j ^ 2) := by
  constructor
  · intro hs j
    exact tendsZero_nonneg_sandwich (fun n => sq_nonneg _)
      (fun n => coord_defect (s n) (hv n) j)
      (tendsZero_scale hs (4 ^ (j + 1)))
  · intro hc ε hε
    obtain ⟨m, hm⟩ := quarter_power_small (3 * ε / 2) (by positivity)
    obtain ⟨N, hN⟩ := prefix_tendsZero s hc 0 m (3 * ε / 2) (by positivity)
    refine ⟨N, ?_⟩
    intro n hn
    rw [abs_of_nonneg (defect_bounds (s n) (hv n)).1]
    have hu := prefix_bound (s n) (hv n) m
    have hp := le_abs_self (prefixEnergy (s n) 0 m)
    have ht := hN n hn
    nlinarith

theorem coord_missing (xs : List ℝ) (j : ℕ) (hj : xs.length ≤ j) : coord xs j = 1 := by
  induction xs generalizing j with
  | nil => rfl
  | cons x xs ih =>
      cases j with
      | zero => simp only [List.length_cons] at hj; omega
      | succ j =>
          exact ih j (by simp only [List.length_cons] at hj; omega)

theorem saturation_forces_growth (s : ℕ → List ℝ) (hv : ∀ n, Valid (s n))
    (hs : Saturates s) : Grows (fun n => (s n).length) := by
  intro k
  cases k with
  | zero => exact ⟨0, by intro n hn; exact Nat.zero_le _⟩
  | succ j =>
      obtain ⟨N, hN⟩ := (saturation_iff s hv).mp hs j (1 / 2) (by norm_num)
      refine ⟨N, ?_⟩
      intro n hn
      change j + 1 ≤ (s n).length
      by_contra hnot
      have hlen : (s n).length ≤ j := by omega
      have hh := hN n hn
      change |coord (s n) j ^ 2| < 1 / 2 at hh
      rw [coord_missing (s n) j hlen] at hh
      norm_num at hh

theorem replicate_coord (m j : ℕ) (x : ℝ) :
    coord (List.replicate m x) j = if j < m then x else 1 := by
  induction m generalizing j with
  | zero => simp [coord]
  | succ m ih =>
      cases j with
      | zero => simp [List.replicate_succ, coord]
      | succ j => simpa [List.replicate_succ, coord] using ih j

/-- Both scales are necessary, not merely one: leaf count and evolutionary depth. -/
theorem collapsed_joint_limit (r : ℕ → ℕ) (x : ℕ → ℝ)
    (hx : ∀ n, 0 ≤ x n ∧ x n ≤ 1) :
    Saturates (fun n => List.replicate (r n) (x n)) ↔
      Grows r ∧ TendsZero (fun n => x n ^ 2) := by
  have hv : ∀ n, Valid (List.replicate (r n) (x n)) :=
    fun n => replicate_valid (x n) (r n) (hx n).1 (hx n).2
  constructor
  · intro hs
    have hg : Grows r := by
      simpa only [List.length_replicate] using saturation_forces_growth _ hv hs
    have hc := (saturation_iff _ hv).mp hs 0
    obtain ⟨N, hN⟩ := hg 1
    have he : ∃ N, ∀ n ≥ N,
        x n ^ 2 = coord (List.replicate (r n) (x n)) 0 ^ 2 := by
      refine ⟨N, ?_⟩
      intro n hn
      rw [replicate_coord, if_pos (by have := hN n hn; omega)]
    exact ⟨hg, tendsZero_eventual_eq hc he⟩
  · rintro ⟨hg, hxlim⟩
    apply (saturation_iff _ hv).mpr
    intro j
    obtain ⟨N, hN⟩ := hg (j + 1)
    apply tendsZero_eventual_eq hxlim
    refine ⟨N, ?_⟩
    intro n hn
    rw [replicate_coord, if_pos (by have := hN n hn; omega)]

end CombFitch
