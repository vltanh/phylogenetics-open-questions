module
public import FastMulRFSCritical.Defs

@[expose] public noncomputable section

namespace FastMulRFSCritical

theorem quartet_mixture {ι : Type*} (w r : ι → ℝ) (hw : ∀ k, 0 ≤ w k)
    (hn : HasSum w 1) (hr : ∀ k, 0 ≤ r k ∧ r k ≤ 1) :
    let p := ∑' k, w k * r k
    let t := ∑' k, w k * r k * (1 - r k)
    0 ≤ p ∧ p ≤ 1 ∧ 0 ≤ t ∧ t ≤ p * (1 - p) := by
  intro p t
  have hp0 (k) : 0 ≤ w k * r k := mul_nonneg (hw k) (hr k).1
  have hp1 (k) : w k * r k ≤ w k := mul_le_of_le_one_right (hw k) (hr k).2
  have hp : HasSum (fun k => w k * r k) p :=
    (hn.summable.of_nonneg_of_le hp0 hp1).hasSum
  have ht0 (k) : 0 ≤ w k * r k * (1 - r k) :=
    mul_nonneg (hp0 k) (sub_nonneg.mpr (hr k).2)
  have ht1 (k) : w k * r k * (1 - r k) ≤ w k * r k :=
    mul_le_of_le_one_right (hp0 k) (sub_le_self _ (hr k).1)
  have ht : HasSum (fun k => w k * r k * (1 - r k)) t :=
    (hp.summable.of_nonneg_of_le ht0 ht1).hasSum
  refine ⟨hp.nonneg hp0, hasSum_le hp1 hp hn, ht.nonneg ht0, ?_⟩
  calc
    t ≤ (1 - 2 * p) * p + p ^ 2 * 1 := by
      apply hasSum_le _ ht ((hp.mul_left (1 - 2 * p)).add (hn.mul_left (p ^ 2)))
      intro k
      nlinarith only [mul_nonneg (hw k) (sq_nonneg (r k - p))]
    _ = p * (1 - p) := by ring

private lemma power_sum_bound {x u y : ℝ} (hu : 0 ≤ u) (hy : 0 ≤ y)
    (hs : u + y ≤ x) (i : ℕ) (hi : 1 ≤ i) : u ^ i + y ^ i ≤ x ^ i := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show i ≠ 0 by omega)
  have hux := (le_add_of_nonneg_right hy).trans hs
  have hyx := (le_add_of_nonneg_left hu).trans hs
  simp only [pow_succ]
  calc
    _ ≤ x ^ d * u + x ^ d * y :=
      add_le_add (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hu hux d) hu)
        (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hy hyx d) hy)
    _ = x ^ d * (u + y) := by rw [mul_add]
    _ ≤ x ^ d * x := mul_le_mul_of_nonneg_left hs (pow_nonneg (hu.trans hux) d)

theorem quartet_term (p t : ℝ) (hp : 0 ≤ p) (hp1 : p ≤ 1) (ht : 0 ≤ t)
    (ht1 : t ≤ p * (1 - p)) (i j : ℕ) (hi : 1 ≤ i) (_hj : 1 ≤ j) :
    let q := 1 - p
    let x := q * (p + t)
    let y := q * t
    let u := p * (q - t)
    2 * y ^ i ≤ x ^ i ∧ u ^ i + y ^ i ≤ x ^ i ∧
      (x ^ i - u ^ i - y ^ i) * y ^ j ≤ (x ^ i - 2 * y ^ i) * u ^ j := by
  intro q x y u
  have hq : 0 ≤ q := sub_nonneg.mpr hp1
  have hy : 0 ≤ y := mul_nonneg hq ht
  have hyu : y ≤ u := by
    dsimp only [y, u, q]
    nlinarith only [ht1]
  have hu := hy.trans hyu
  have hsum : u + y ≤ x := by
    dsimp only [u, y, x]
    nlinarith only [mul_nonneg hp ht]
  have hpower := power_sum_bound hu hy hsum i hi
  have hiyu := pow_le_pow_left₀ hy hyu i
  have hx : 2 * y ^ i ≤ x ^ i := by linarith
  refine ⟨hx, hpower, ?_⟩
  exact mul_le_mul (by linarith : x ^ i - u ^ i - y ^ i ≤ x ^ i - 2 * y ^ i)
    (pow_le_pow_left₀ hy hyu j) (pow_nonneg hy j) (sub_nonneg.mpr hx)

end FastMulRFSCritical
