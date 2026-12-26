import MultiplicityBalance.Defs

set_option autoImplicit false

namespace MultiplicityBalance

open scoped BigOperators

variable {L : Type*} [Fintype L]

theorem mean_const (p : Weights L) (c : ℝ) : mean p (fun _ => c) = c := by
  simp [mean, ← Finset.sum_mul, p.total]

theorem mean_sub (p : Weights L) (x y : L → ℝ) :
    mean p (fun l => x l - y l) = mean p x - mean p y := by
  simp [mean, mul_sub, Finset.sum_sub_distrib]

theorem mean_mono (p : Weights L) {x y : L → ℝ} (h : ∀ l, x l ≤ y l) :
    mean p x ≤ mean p y := by
  exact Finset.sum_le_sum (fun l _ => mul_le_mul_of_nonneg_left (h l) (p.nonneg l))

theorem mean_strict (p : Weights L) {x y : L → ℝ} (h : ∀ l, x l < y l) :
    mean p x < mean p y := by
  have hp : 0 < ∑ l, p.value l := by rw [p.total]; norm_num
  obtain ⟨l, hl, hpl⟩ :=
    (Finset.sum_pos_iff_of_nonneg (fun i _ => p.nonneg i)).mp hp
  exact Finset.sum_lt_sum
    (fun i _ => mul_le_mul_of_nonneg_left (h i).le (p.nonneg i))
    ⟨l, hl, mul_lt_mul_of_pos_left (h l) hpl⟩

theorem difference_sum (p q : Weights L) :
    ∑ l, (p.value l - q.value l) = 0 := by
  rw [Finset.sum_sub_distrib, p.total, q.total]
  ring

theorem mean_difference (p q : Weights L) (x : L → ℝ) :
    mean p x - mean q x = ∑ l, (p.value l - q.value l) * x l := by
  simp [mean, sub_mul, Finset.sum_sub_distrib]

theorem imbalance_nonnegative (p q : Weights L) : 0 ≤ imbalance p q := by
  exact Finset.sum_nonneg (fun l _ => le_max_right _ _)

theorem imbalance_le_one (p q : Weights L) : imbalance p q ≤ 1 := by
  calc
    imbalance p q ≤ ∑ l, p.value l := by
      apply Finset.sum_le_sum
      intro l _
      exact max_le (sub_le_self _ (q.nonneg l)) (p.nonneg l)
    _ = 1 := p.total

theorem twice_imbalance (p q : Weights L) :
    2 * imbalance p q = ∑ l, |p.value l - q.value l| := by
  have hpoint (l : L) :
      2 * max (p.value l - q.value l) 0 =
        |p.value l - q.value l| + (p.value l - q.value l) := by
    by_cases h : 0 ≤ p.value l - q.value l
    · rw [max_eq_left h, abs_of_nonneg h]; ring
    · rw [max_eq_right (le_of_lt (lt_of_not_ge h)), abs_of_neg (lt_of_not_ge h)]
      ring
  rw [imbalance, Finset.mul_sum]
  simp_rw [hpoint]
  rw [Finset.sum_add_distrib, difference_sum, add_zero]

theorem imbalance_zero_iff (p q : Weights L) :
    imbalance p q = 0 ↔ p.value = q.value := by
  constructor
  · intro h
    have hs : (∑ l, |p.value l - q.value l|) = 0 := by
      rw [← twice_imbalance, h]; ring
    have hz := (Finset.sum_eq_zero_iff_of_nonneg
      (fun l (_ : l ∈ Finset.univ) => abs_nonneg (p.value l - q.value l))).mp hs
    funext l
    exact sub_eq_zero.mp (abs_eq_zero.mp (hz l (Finset.mem_univ l)))
  · intro h
    simp [imbalance, h]

theorem imbalance_positive (p q : Weights L) (h : p.value ≠ q.value) :
    0 < imbalance p q := by
  exact lt_of_le_of_ne (imbalance_nonnegative p q)
    (Ne.symm (fun hz => h ((imbalance_zero_iff p q).mp hz)))

theorem bias_bound (p q : Weights L) (u : L → ℝ) (lo hi : ℝ)
    (hu : ∀ l, lo ≤ u l ∧ u l ≤ hi) :
    mean p u - mean q u ≤ (hi - lo) * imbalance p q := by
  have hpoint (l : L) : (p.value l - q.value l) * (u l - lo) ≤
      (hi - lo) * max (p.value l - q.value l) 0 := by
    by_cases hd : 0 ≤ p.value l - q.value l
    · rw [max_eq_left hd]
      nlinarith [mul_nonneg hd (sub_nonneg.mpr (hu l).2)]
    · rw [max_eq_right (le_of_lt (lt_of_not_ge hd))]
      nlinarith [mul_nonpos_of_nonpos_of_nonneg
        (le_of_lt (lt_of_not_ge hd)) (sub_nonneg.mpr (hu l).1)]
  have hs := Finset.sum_le_sum (fun l (_ : l ∈ Finset.univ) => hpoint l)
  simpa [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul,
    p.total, q.total, ← Finset.mul_sum, ← mean_difference, imbalance] using hs

/-- Exact worst-case certificate when every locus has sister/cross gap at least gamma. -/
theorem pooled_margin_bound (p q : Weights L) (u g : L → ℝ)
    (gamma D : ℝ) (hu : ∀ l, gamma ≤ u l ∧ u l ≤ D)
    (hg : ∀ l, gamma ≤ g l) :
    gamma - (D - gamma) * imbalance p q ≤ mean q u - mean p (fun l => u l - g l) := by
  have hb := bias_bound p q u gamma D hu
  have hm : gamma ≤ mean p g := by
    rw [← mean_const p gamma]
    exact mean_mono p hg
  rw [mean_sub]
  linarith

theorem extremal_bias (p q : Weights L) (lo hi : ℝ) :
    mean p (extremalLevel p q lo hi) - mean q (extremalLevel p q lo hi) =
      (hi - lo) * imbalance p q := by
  have hpoint (l : L) : (p.value l - q.value l) * extremalLevel p q lo hi l =
      lo * (p.value l - q.value l) + (hi - lo) * max (p.value l - q.value l) 0 := by
    by_cases h : q.value l < p.value l
    · simp [extremalLevel, h, max_eq_left (sub_nonneg.mpr h.le)]
      ring
    · simp [extremalLevel, h, max_eq_right (sub_nonpos.mpr (le_of_not_gt h))]
      <;> ring
  rw [mean_difference]
  simp_rw [hpoint]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, difference_sum, mul_zero, zero_add,
    ← Finset.mul_sum]
  rfl

theorem sharp_margin (p q : Weights L) (gamma D : ℝ) :
    mean q (extremalLevel p q gamma D) -
      mean p (fun l => extremalLevel p q gamma D l - gamma) =
        gamma - (D - gamma) * imbalance p q := by
  rw [mean_sub, mean_const]
  linarith [extremal_bias p q gamma D]

theorem extremal_valid (p q : Weights L) (gamma D : ℝ) (h : gamma ≤ D) (l : L) :
    gamma ≤ extremalLevel p q gamma D l ∧ extremalLevel p q gamma D l ≤ D := by
  unfold extremalLevel
  split_ifs <;> constructor <;> linarith

theorem strict_robustness_iff (p q : Weights L) (gamma D : ℝ) (h : gamma ≤ D) :
    (∀ u g : L → ℝ, (∀ l, gamma ≤ u l ∧ u l ≤ D) →
      (∀ l, gamma ≤ g l ∧ g l ≤ u l) →
      mean p (fun l => u l - g l) < mean q u) ↔
    0 < gamma - (D - gamma) * imbalance p q := by
  constructor
  · intro hs
    have hv := hs (extremalLevel p q gamma D) (fun _ => gamma)
      (extremal_valid p q gamma D h)
      (fun l => ⟨le_rfl, (extremal_valid p q gamma D h l).1⟩)
    linarith [sharp_margin p q gamma D]
  · intro hs u g hu hg
    have hb := pooled_margin_bound p q u g gamma D hu (fun l => (hg l).1)
    linarith

end MultiplicityBalance
