module

public import WeightedSoftwired.Profile

@[expose] public section

namespace WeightedSoftwired

theorem no_positive_scaling {r u v : ℝ} (hr : 1 < r) (hu : 0 < u) (huv : u < v) :
    ¬∃ a b : ℝ, ∀ p q : ℕ, 0 < p → 0 < q →
      (a * (p : ℝ) ≤ b * (q : ℝ) ↔ atom r v q ≤ atom r u p) := by
  rintro ⟨a,b,h⟩
  have hv := hu.trans huv
  have hab : b < a := by
    by_contra! hba
    have hh := (h 1 1 (by decide) (by decide)).mp (by simpa using hba)
    have hp := pow_pos (zero_lt_one.trans hr) (1+1 : ℕ)
    exact (not_lt_of_ge hh) ((div_lt_div_iff_of_pos_right hp).mpr huv)
  obtain ⟨d,hd⟩ := exists_nat_gt (Real.log v / Real.log r - Real.log u / Real.log r)
  obtain ⟨n,hn⟩ := exists_nat_gt (b*d/(a-b))
  have hh := h (n+1) (n+1+d) (by omega) (by omega)
  have hcost : cost r u (n+1) ≤ cost r v (n+1+d) := by
    unfold cost
    push_cast
    linarith
  have hle := hh.mpr ((weighted_order hr hv hu (n+1+d) (n+1)).mpr hcost)
  have hlt := (div_lt_iff₀ (sub_pos.mpr hab)).mp hn
  push_cast at hle
  nlinarith

theorem cuts_separate (x y : ℝ)
    (h : ∀ n p q : ℕ, 0 < n → ((n:ℝ)*x + p ≤ q ↔ (n:ℝ)*y + p ≤ q)) :
    x = y := by
  have cuts (z : ℚ) : x ≤ (z:ℝ) ↔ y ≤ z := by
    have hz : (0 : ℝ) < z.den := by exact_mod_cast z.den_pos
    have hn : (z.num : ℝ) = (z.num.toNat : ℝ) - ((-z.num).toNat : ℝ) := by
      exact_mod_cast (Int.toNat_sub_toNat_neg z.num).symm
    rw [Rat.cast_def,le_div_iff₀ hz,le_div_iff₀ hz,hn,le_sub_iff_add_le,
        le_sub_iff_add_le,mul_comm x,mul_comm y]
    exact h _ _ _ z.den_pos
  rcases lt_trichotomy x y with he | he | he
  · obtain ⟨q,hx,hy⟩ := exists_rat_btwn he
    exact False.elim ((not_le_of_gt hy) ((cuts q).mp hx.le))
  · exact he
  · obtain ⟨q,hy,hx⟩ := exists_rat_btwn he
    exact False.elim ((not_le_of_gt hx) ((cuts q).mpr hy.le))

/-- Repeated-weight comparisons with arbitrary total mutation counts determine
the relative additive penalty, even when ties matter. -/
theorem additive_forced {r u v a b : ℝ} (hr : 1 < r) (hu : 0 < u) (hv : 0 < v)
    (h : ∀ n p q : ℕ, 0 < n →
      ((p:ℝ) + n*a ≤ (q:ℝ) + n*b ↔ atom r (v^n) q ≤ atom r (u^n) p)) :
    a-b = Real.log v / Real.log r - Real.log u / Real.log r := by
  apply cuts_separate
  intro n p q hn
  have hx := h n p q hn
  rw [weighted_order hr (pow_pos hv _) (pow_pos hu _)] at hx
  simp only [cost, Real.log_pow, mul_div_assoc] at hx
  constructor
  · intro hh
    have he := hx.mp (by nlinarith)
    nlinarith
  · intro hh
    have he := hx.mpr (by nlinarith)
    nlinarith

end WeightedSoftwired
