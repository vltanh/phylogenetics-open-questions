import CorrelatedToB.Defs

namespace CorrelatedToB

theorem denominator_pos (ρ : ℝ) (hρ : UnitInterval ρ) (c₀ c₁ : ℕ)
    (hc : 0 < c₀ + c₁) :
    0 < 1 + ((c₀ : ℝ) + (c₁ : ℝ) - 1) * ρ := by
  have hnNat : 1 ≤ c₀ + c₁ := by omega
  have hn : (1 : ℝ) ≤ (c₀ : ℝ) + (c₁ : ℝ) := by exact_mod_cast hnNat
  nlinarith [mul_nonneg (sub_nonneg.mpr hn) hρ.1]

theorem draw_sum (γ ρ : ℝ) (hρ : UnitInterval ρ) (c₀ c₁ : ℕ) :
    draw γ ρ c₀ c₁ false + draw γ ρ c₀ c₁ true = 1 := by
  by_cases hc : c₀ + c₁ = 0
  · simp [draw, hc, base]
  · have hd := ne_of_gt (denominator_pos ρ hρ c₀ c₁ (Nat.pos_of_ne_zero hc))
    have hn : ¬(c₀ = 0 ∧ c₁ = 0) := by omega
    simp [draw, hc, base, hn]
    push_cast
    rw [← add_div]
    exact (div_eq_iff hd).mpr (by ring)

theorem draw_nonneg (γ ρ : ℝ) (hγ : UnitInterval γ) (hρ : UnitInterval ρ)
    (c₀ c₁ : ℕ) (b : Bool) : 0 ≤ draw γ ρ c₀ c₁ b := by
  have hbase : 0 ≤ base γ b := by cases b <;> simp [base] <;> linarith [hγ.1, hγ.2]
  by_cases hc : c₀ + c₁ = 0
  · simpa [draw, hc] using hbase
  · have hd := le_of_lt (denominator_pos ρ hρ c₀ c₁ (Nat.pos_of_ne_zero hc))
    simp only [draw, hc, if_false]
    apply div_nonneg _ hd
    exact add_nonneg (mul_nonneg (sub_nonneg.mpr hρ.2) hbase)
      (mul_nonneg hρ.1 (by split <;> positivity))

/-- The literal predictive rule is stochastic, including both correlation endpoints. -/
theorem draw_stochastic (γ ρ : ℝ) (hγ : UnitInterval γ) (hρ : UnitInterval ρ)
    (c₀ c₁ : ℕ) :
    0 ≤ draw γ ρ c₀ c₁ false ∧ 0 ≤ draw γ ρ c₀ c₁ true ∧
      draw γ ρ c₀ c₁ false + draw γ ρ c₀ c₁ true = 1 :=
  ⟨draw_nonneg γ ρ hγ hρ c₀ c₁ false,
    draw_nonneg γ ρ hγ hρ c₀ c₁ true, draw_sum γ ρ hρ c₀ c₁⟩

/-- The adjacent-transposition identity underlying exchangeable routing. -/
theorem draw_swap (γ ρ : ℝ) (hρ : UnitInterval ρ) (c₀ c₁ : ℕ) :
    draw γ ρ c₀ c₁ false * draw γ ρ (c₀ + 1) c₁ true =
      draw γ ρ c₀ c₁ true * draw γ ρ c₀ (c₁ + 1) false := by
  by_cases hc : c₀ + c₁ = 0
  · have h₀ : c₀ = 0 := by omega
    have h₁ : c₁ = 0 := by omega
    subst c₀; subst c₁
    simp [draw, base]
    ring
  · have hleft : c₀ + 1 + c₁ ≠ 0 := by omega
    have hright : c₀ + (c₁ + 1) ≠ 0 := by omega
    simp only [draw, hc, hleft, hright, if_false, base,
      Bool.false_eq_true, ↓reduceIte]
    push_cast
    have he : (c₀ : ℝ) + 1 + c₁ - 1 = c₀ + (c₁ + 1) - 1 := by ring
    rw [he]
    ring

/-- Joint word probabilities depend only on the multiset of parental choices. -/
theorem route_permutation (γ ρ : ℝ) (hρ : UnitInterval ρ)
    {u v : List Bool} (h : u.Perm v) (c₀ c₁ : ℕ) :
    routeWeight γ ρ c₀ c₁ u = routeWeight γ ρ c₀ c₁ v := by
  induction h generalizing c₀ c₁ with
  | nil => rfl
  | cons b h ih => cases b <;> simp only [routeWeight] <;> rw [ih]
  | swap b a w =>
      cases a <;> cases b
      · rfl
      · simp only [routeWeight]
        have hs := draw_swap γ ρ hρ c₀ c₁
        first
        | simpa only [mul_assoc] using congrArg
            (fun x => x * routeWeight γ ρ (c₀ + 1) (c₁ + 1) w) hs.symm
        | simpa only [mul_assoc] using congrArg
            (fun x => x * routeWeight γ ρ (c₀ + 1) (c₁ + 1) w) hs
      · simp only [routeWeight]
        have hs := draw_swap γ ρ hρ c₀ c₁
        first
        | simpa only [mul_assoc] using congrArg
            (fun x => x * routeWeight γ ρ (c₀ + 1) (c₁ + 1) w) hs
        | simpa only [mul_assoc] using congrArg
            (fun x => x * routeWeight γ ρ (c₀ + 1) (c₁ + 1) w) hs.symm
      · rfl
  | trans h₁ h₂ ih₁ ih₂ => exact (ih₁ c₀ c₁).trans (ih₂ c₀ c₁)

/-- Summing all continuations gives one after every history, which together
with exchangeability yields deletion consistency of parental assignments. -/
theorem routing_completion_mass (γ ρ : ℝ) (hρ : UnitInterval ρ)
    (n c₀ c₁ : ℕ) : completionMass γ ρ c₀ c₁ n = 1 := by
  induction n generalizing c₀ c₁ with
  | zero => rfl
  | succ n ih =>
      simp only [completionMass, ih, mul_one]
      exact draw_sum γ ρ hρ c₀ c₁

theorem draw_zero_true (ρ : ℝ) (c : ℕ) : draw 0 ρ c 0 true = 0 := by
  simp [draw, base]

theorem draw_one_false (ρ : ℝ) (c : ℕ) : draw 1 ρ 0 c false = 0 := by
  simp [draw, base]

theorem draw_zero_false (ρ : ℝ) (hρ : UnitInterval ρ) (c : ℕ) :
    draw 0 ρ c 0 false = 1 := by
  simpa only [draw_zero_true, add_zero] using draw_sum 0 ρ hρ c 0

theorem draw_one_true (ρ : ℝ) (hρ : UnitInterval ρ) (c : ℕ) :
    draw 1 ρ 0 c true = 1 := by
  simpa only [draw_one_false, zero_add] using draw_sum 1 ρ hρ 0 c

/-- Fixing an inheritance parameter to a vertex deletes its other parent for
every correlation value; this justifies the published graph specialization. -/
theorem routing_vertices (ρ : ℝ) (hρ : UnitInterval ρ) (w : List Bool) :
    (routeWeight 0 ρ 0 0 w = if w.all (fun b => !b) then 1 else 0) ∧
    (routeWeight 1 ρ 0 0 w = if w.all id then 1 else 0) := by
  have h₀ : ∀ c, routeWeight 0 ρ c 0 w = if w.all (fun b => !b) then 1 else 0 := by
    induction w with
    | nil => intro c; simp [routeWeight]
    | cons b w ih =>
        intro c
        cases b <;> simp [routeWeight, draw_zero_true, draw_zero_false ρ hρ, ih]
  have h₁ : ∀ c, routeWeight 1 ρ 0 c w = if w.all id then 1 else 0 := by
    clear h₀
    induction w with
    | nil => intro c; simp [routeWeight]
    | cons b w ih =>
        intro c
        cases b <;> simp [routeWeight, draw_one_false, draw_one_true ρ hρ, ih]
  exact ⟨h₀ 0, h₁ 0⟩

theorem single_lineage (γ ρ : ℝ) (b : Bool) :
    routeWeight γ ρ 0 0 [b] = base γ b := by
  cases b <;> simp [routeWeight, draw]

theorem independent_draw (γ : ℝ) (c₀ c₁ : ℕ) (b : Bool) :
    draw γ 0 c₀ c₁ b = base γ b := by simp [draw]

/-- After the first choice, common inheritance copies the same parent. -/
theorem common_pure_draw (γ : ℝ) (c : ℕ) (hc : 0 < c) :
    draw γ 1 c 0 false = 1 ∧ draw γ 1 c 0 true = 0 ∧
    draw γ 1 0 c false = 0 ∧ draw γ 1 0 c true = 1 := by
  have hz : c ≠ 0 := Nat.ne_of_gt hc
  have hr : (c : ℝ) ≠ 0 := by exact_mod_cast hz
  have he : (1 : ℝ) + ((c : ℝ) - 1) = (c : ℝ) := by ring
  simp [draw, base, hz, he, hr]

end CorrelatedToB
