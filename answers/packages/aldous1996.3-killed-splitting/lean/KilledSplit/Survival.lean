module
public import KilledSplit.Defs

public noncomputable section
namespace KilledSplit

theorem success_pos (s : ℕ → ℝ) (hs : ∀ k, 0<s k) (t : Tree) : 0<success s t := by
  induction t with
  | leaf => norm_num [success]
  | fork t u ht hu => exact mul_pos (mul_pos (hs _) ht) hu

theorem constant_success (s : ℕ → ℝ) (r : ℝ) (hr : ∀ k, s k=r) (t : Tree) :
    success s t = r ^ forks t := by
  induction t with
  | leaf => simp [success, forks]
  | fork t u ht hu => rw [success, forks, hr, ht, hu, pow_succ, pow_add]; ring

theorem comb_size (k : ℕ) : forks (comb k) = k := by
  induction k with
  | zero => rfl
  | succ k ih => simp [comb, forks, ih]

/-- Only the two specified rotations have to be in the support at each size. -/
theorem rotation_criterion (P : Tree → ℝ) (s : ℕ → ℝ) (hs : ∀ k, 0<s k)
    (left : ∀ k, P (.fork (.fork .leaf .leaf) (comb k)) ≠ 0)
    (right : ∀ k, P (.fork .leaf (.fork .leaf (comb k))) ≠ 0) :
    Preserved P s ↔ ∀ k, s k=s 0 := by
  constructor
  · rintro ⟨z,hz⟩ k
    let l := Tree.fork (.fork .leaf .leaf) (comb k)
    let r := Tree.fork .leaf (.fork .leaf (comb k))
    have cost (t : Tree) (ht : P t ≠ 0) : success s t = z (forks t) := by
      apply mul_left_cancel₀ ht
      simpa only [mul_comm (P t) (z (forks t))] using hz t
    have hl := cost l (left k)
    have hr := cost r (right k)
    have same : forks l = forks r := by simp [l, r, forks, comb_size, Nat.add_comm]
    have he : success s l = success s r := hl.trans ((congrArg z same).trans hr.symm)
    simp only [l, r, success, forks, comb_size, Nat.zero_add, Nat.add_zero, one_mul, mul_one] at he
    have hk : 1+k=k+1 := Nat.add_comm _ _
    rw [hk] at he
    have cp := success_pos s hs (comb k)
    have zero : (s k - s 0) * (s (k+1) * success s (comb k)) = 0 := by
      linear_combination -he
    exact sub_eq_zero.mp ((mul_eq_zero.mp zero).resolve_right (mul_pos (hs _) cp).ne')
  · intro h
    refine ⟨fun n => s 0 ^ n, fun t => ?_⟩
    rw [constant_success s (s 0) h, mul_comm]

private def spineProduct (s : ℕ → ℝ) : ℕ → ℝ
  | 0 => 1
  | k+1 => s k * spineProduct s k

theorem comb_exception (P : Tree → ℝ) (s : ℕ → ℝ)
    (support : ∀ t, P t ≠ 0 → Spinal t) : Preserved P s := by
  have spinal (t : Tree) (h : Spinal t) : success s t = spineProduct s (forks t) := by
    induction h with
    | leaf => rfl
    | left h ih => simp [success, forks, spineProduct, ih]
    | right h ih => simp [success, forks, spineProduct, ih]
  refine ⟨spineProduct s, fun t => ?_⟩
  by_cases h : P t = 0
  · simp [h]
  · rw [spinal t (support t h), mul_comm]

theorem rate_ratio (splitRate κ : ℕ → ℝ) (hSplit : ∀ k, 0<splitRate k) (hκ : ∀ k, 0≤κ k) (k : ℕ) :
    race (splitRate k) (κ k) = race (splitRate 0) (κ 0) ↔ κ k / splitRate k = κ 0 / splitRate 0 := by
  unfold race
  rw [div_eq_div_iff (add_pos_of_pos_of_nonneg (hSplit k) (hκ k)).ne'
    (add_pos_of_pos_of_nonneg (hSplit 0) (hκ 0)).ne',
    div_eq_div_iff (hSplit k).ne' (hSplit 0).ne']
  constructor <;> intro h <;> linarith only [h]

/-- Equality of the three-to-two rate ratio is pointwise in the binary split fraction. -/
theorem split_intensities (x : ℝ) :
    2 * (1-x^3-(1-x)^3) = 3 * (1-x^2-(1-x)^2) := by ring

/-- The two four-leaf shapes give an exact conditional probability after normalizing. -/
theorem quartet_formula (s : ℕ → ℝ) (hs : ∀ k, 0<s k) (b : ℝ) (hb : 0<b) (hb' : b<1) :
    let c := Tree.fork .leaf .leaf
    let bal := success s (.fork c c)
    let unbal := success s (comb 3)
    b*bal / (b*bal+(1-b)*unbal) = tiltedBalance b (s 0) (s 1) := by
  dsimp [success, forks, comb, tiltedBalance]
  have p0 := hs 0
  have p1 := hs 1
  have p2 := hs 2
  have q : 0 < 1-b := sub_pos.mpr hb'
  field_simp (disch := positivity)
  <;> ring

/-- With constant positive killing and a higher three-tag split rate, balance decreases. -/
theorem quartet_decreases (b a d κ : ℝ) (hb : 0<b) (hb' : b<1) (ha : 0<a)
    (had : a<d) (hk : 0<κ) : tiltedBalance b (race a κ) (race d κ) < b := by
  have hd := ha.trans had
  have lt : race a κ < race d κ := by
    unfold race
    rw [div_lt_div_iff₀ (add_pos ha hk) (add_pos hd hk)]
    nlinarith [mul_pos (sub_pos.mpr had) hk]
  have sa : 0<race a κ := div_pos ha (add_pos ha hk)
  have sd : 0<race d κ := div_pos hd (add_pos hd hk)
  have den : 0<b*race a κ+(1-b)*race d κ := by positivity
  rw [tiltedBalance, div_lt_iff₀ den]
  nlinarith [mul_pos (mul_pos hb (sub_pos.mpr hb')) (sub_pos.mpr lt)]

end KilledSplit
