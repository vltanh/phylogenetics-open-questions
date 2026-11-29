import StarGuide.Defs

namespace StarGuide

lemma missing_nonneg {t r : ℕ} (G : Graph t r) (x y : Node t r) : 0 ≤ missing G x y := by
  cases x <;> cases y <;> simp [missing] <;> split_ifs <;> norm_num

lemma missing_le_one {t r : ℕ} (G : Graph t r) (x y : Node t r) : missing G x y ≤ 1 := by
  cases x <;> cases y <;> simp [missing] <;> split_ifs <;> norm_num

lemma missing_symm {t r : ℕ} (G : Graph t r) (x y : Node t r) :
    missing G x y = missing G y x := by
  cases x with
  | none => cases y <;> rfl
  | some x =>
    cases y with
    | none => rfl
    | some y =>
      by_cases h : x = y
      · subst y
        rfl
      · simp [missing, h, Ne.symm h, G.symmetric x y]

lemma letter_self {t r : ℕ} (D : ℤ) (G : Graph t r) (x : Node t r) :
    letterDistance D G x x = 0 := by simp [letterDistance]

lemma letter_symm {t r : ℕ} (D : ℤ) (G : Graph t r) (x y : Node t r) :
    letterDistance D G x y = letterDistance D G y x := by
  by_cases heq : x = y
  · subst y
    rfl
  have hrev : y ≠ x := Ne.symm heq
  simp only [letterDistance, if_neg heq, if_neg hrev, missing_symm G x y]
  by_cases hx : x = none <;> by_cases hy : y = none <;> simp [hx, hy]

lemma letter_bounds {t r : ℕ} (D : ℤ) (G : Graph t r) {x y : Node t r} (hne : x ≠ y) :
    D ≤ letterDistance D G x y ∧ letterDistance D G x y ≤ D + 2 := by
  have hl := missing_nonneg G x y
  have hu := missing_le_one G x y
  by_cases hh : x = none ∨ y = none
  · simp only [letterDistance, if_neg hne, if_pos hh]
    omega
  · simp only [letterDistance, if_neg hne, if_neg hh]
    omega

lemma letter_le_twice {t r : ℕ} {D : ℤ} (G : Graph t r) (hD : 2 ≤ D)
    (x y : Node t r) : letterDistance D G x y ≤ 2 * D := by
  by_cases h : x = y
  · subst y
    rw [letter_self]
    omega
  · have hu := (letter_bounds D G h).2
    omega

lemma symbol_self {t r : ℕ} (D : ℤ) (G : Graph t r) (x : Symbol t r) :
    symbolDistance D G x x = 0 := by cases x <;> simp [symbolDistance, letter_self]

lemma symbol_symm {t r : ℕ} (D : ℤ) (G : Graph t r) (x y : Symbol t r) :
    symbolDistance D G x y = symbolDistance D G y x := by
  cases x <;> cases y <;> simp [symbolDistance, letter_symm]

theorem symbol_bounds {t r : ℕ} (D : ℤ) (G : Graph t r) {x y : Symbol t r} (hne : x ≠ y) :
    D ≤ symbolDistance D G x y ∧ symbolDistance D G x y ≤ D + 2 := by
  cases x with
  | none =>
    cases y with
    | none => exact False.elim (hne rfl)
    | some y =>
      change D ≤ D ∧ D ≤ D + 2
      omega
  | some x =>
    cases y with
    | none =>
      change D ≤ D ∧ D ≤ D + 2
      omega
    | some y =>
      have hxy : x ≠ y := fun h => hne (congrArg some h)
      exact letter_bounds D G hxy

theorem scoring_is_metric {t r : ℕ} {D : ℤ} (G : Graph t r) (hD : 2 ≤ D) :
    IsMetricScoring (symbolDistance D G) := by
  refine ⟨symbol_self D G, symbol_symm D G, ?_, ?_⟩
  · intro x y hxy
    have h := (symbol_bounds D G hxy).1
    omega
  · intro x y z
    by_cases hxy : x = y
    · subst y
      simp [symbol_self]
    by_cases hyz : y = z
    · subst z
      simp [symbol_self]
    have h₁ := (symbol_bounds D G hxy).1
    have h₂ := (symbol_bounds D G hyz).1
    by_cases hxz : x = z
    · subst z
      rw [symbol_self]
      omega
    · have h₃ := (symbol_bounds D G hxz).2
      omega

/- Taking D=2q+3 gives a positive-distance ratio at most 1+1/q.
   q and D are fixed independently of the graph size. -/
theorem near_uniform {t r : ℕ} (G : Graph t r) (q : ℕ) (hq : 1 ≤ q)
    (x y u v : Symbol t r) (hxy : x ≠ y) (huv : u ≠ v) :
    (q : ℤ) * symbolDistance (2 * (q : ℤ) + 3) G x y ≤
      ((q : ℤ) + 1) * symbolDistance (2 * (q : ℤ) + 3) G u v := by
  have hu := (symbol_bounds (2 * (q : ℤ) + 3) G hxy).2
  have hl := (symbol_bounds (2 * (q : ℤ) + 3) G huv).1
  have h₁ := mul_le_mul_of_nonneg_left hu (show 0 ≤ (q : ℤ) by positivity)
  have h₂ := mul_le_mul_of_nonneg_left hl (show 0 ≤ (q : ℤ) + 1 by positivity)
  nlinarith

lemma letter_hub {t r : ℕ} (D : ℤ) (G : Graph t r) (x : Vertex t r) :
    letterDistance D G none (some x) = D := by simp [letterDistance, missing]

lemma letter_real {t r : ℕ} (D : ℤ) (G : Graph t r) {x y : Vertex t r} (hne : x ≠ y) :
    letterDistance D G (some x) (some y) = D + 1 + missing G (some x) (some y) := by
  simp [letterDistance, hne]

lemma hub_indicator_nonneg {t r : ℕ} (x : Node t r) : 0 ≤ hubIndicator x := by
  unfold hubIndicator
  split_ifs <;> norm_num

lemma letter_with_hub_correction {t r : ℕ} (D : ℤ) (G : Graph t r)
    {x y : Node t r} (hne : x ≠ y) :
    D + 1 ≤ letterDistance D G x y + hubIndicator x + hubIndicator y := by
  cases x with
  | none =>
    cases y with
    | none => exact False.elim (hne rfl)
    | some y => simp [letterDistance, missing, hubIndicator]
  | some x =>
    cases y with
    | none => simp [letterDistance, missing, hubIndicator]
    | some y =>
      have hxy : x ≠ y := fun h => hne (congrArg some h)
      rw [letter_real D G hxy]
      have h := missing_nonneg G (some x) (some y)
      simp only [hubIndicator, Option.some_ne_none, ↓reduceIte, add_zero]
      omega

end StarGuide
