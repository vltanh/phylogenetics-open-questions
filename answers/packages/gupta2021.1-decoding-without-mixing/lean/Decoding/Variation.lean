module
public import Decoding.Modes

@[expose] public noncomputable section

namespace Decoding

namespace Modes

lemma tv_mixture (b m : ℕ) (δ : ℝ) :
    tv (nonstationaryAlignment b m δ) (stationaryAlignment b) =
      |(1-2*δ)^m/2| * tv (blockLaw b false) (blockLaw b true) := by
  have diff (bits : Fin b → Bool) :
      mass (nonstationaryAlignment b m δ) (· = bits) - mass (stationaryAlignment b) (· = bits) =
        (1-2*δ)^m/2 * (mass (blockLaw b false) (· = bits) - mass (blockLaw b true) (· = bits)) := by
    rw [nonstationaryAlignment, stationaryAlignment, mass_bind, mass_bind, mean_mode,
      mean_bernoulli, Bool.not_false]
    ring
  unfold tv
  simp only [diff, abs_mul, ← Finset.mul_sum, mul_div_assoc]

private lemma binary_prod (b : ℕ) (f : Bool → ℝ) :
    (∑ bits : Fin b → Bool, ∏ i : Fin b, f (bits i)) = (f true + f false)^b := by
  simpa [Fintype.sum_bool] using
    (Fintype.prod_sum (κ := fun _ : Fin b => Bool) (fun (_ : Fin b) i => f i)).symm

lemma block_total (b : ℕ) (z : Bool) :
    (∑ bits : Fin b → Bool, mass (blockLaw b z) (· = bits)) = 1 := by
  simp only [mass_block]
  rw [binary_prod b (fun i => if i then matchProb z else 1 - matchProb z)]
  simp

private lemma single_nonneg (z i : Bool) :
    0 ≤ if i then matchProb z else 1 - matchProb z := by
  cases z <;> cases i <;> norm_num [matchProb]

lemma block_nonneg (b : ℕ) (z : Bool) (bits : Fin b → Bool) :
    0 ≤ mass (blockLaw b z) (· = bits) := by
  rw [mass_block]
  exact Finset.prod_nonneg fun _ _ => single_nonneg _ _

lemma affinity (b : ℕ) :
    (∑ bits : Fin b → Bool,
      Real.sqrt (mass (blockLaw b false) (· = bits) * mass (blockLaw b true) (· = bits))) =
        (Real.sqrt (27/50) + 1/5)^b := by
  let w (z i : Bool) : ℝ := if i then matchProb z else 1 - matchProb z
  have prod (bits : Fin b → Bool) :
      Real.sqrt (mass (blockLaw b false) (· = bits) * mass (blockLaw b true) (· = bits)) =
        ∏ i : Fin b, Real.sqrt (w false (bits i) * w true (bits i)) := by
    rw [mass_block, mass_block, ← Finset.prod_mul_distrib]
    exact Real.sqrt_prod _ fun _ _ => mul_nonneg (single_nonneg _ _) (single_nonneg _ _)
  simp only [prod]
  rw [binary_prod b (fun i => Real.sqrt (w false i * w true i))]
  have h1 : w false true * w true true = 27 / 50 := by norm_num [w, matchProb]
  have h2 : w false false * w true false = (1 / 5)^2 := by norm_num [w, matchProb]
  rw [h1, h2, Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1 / 5)]

private lemma affinity_point {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    x + y - 2 * Real.sqrt (x*y) ≤ |x - y| := by
  rcases le_total x y with h | h
  · have hm := Real.sqrt_le_sqrt (show x^2 ≤ x*y by
      rw [pow_two]
      exact mul_le_mul_of_nonneg_left h hx)
    rw [Real.sqrt_sq hx] at hm
    linarith [neg_le_abs (x-y)]
  · have hm := Real.sqrt_le_sqrt (show y^2 ≤ x*y by
      rw [pow_two]
      exact mul_le_mul_of_nonneg_right h hy)
    rw [Real.sqrt_sq hy] at hm
    linarith [le_abs_self (x-y)]

lemma tv_blocks (b : ℕ) :
    1 - (Real.sqrt (27/50) + 1/5)^b ≤ tv (blockLaw b false) (blockLaw b true) := by
  have h := Finset.sum_le_sum (s := Finset.univ) fun bits _ =>
    affinity_point (block_nonneg b false bits) (block_nonneg b true bits)
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, block_total, block_total,
    affinity] at h
  unfold tv
  linarith

end Modes

theorem alignmentTVStrong (b m : ℕ) (δ : ℝ) (small : δ ≤ 1/2) :
    (1-2*δ)^m/2 * (1 - (187/200 : ℝ)^b) ≤
      tv (nonstationaryAlignment b m δ) (stationaryAlignment b) := by
  have hd : 0 ≤ 1-2*δ := by linarith
  have hm : 0 ≤ (1-2*δ)^m/2 := by positivity
  rw [Modes.tv_mixture, abs_of_nonneg hm]
  apply mul_le_mul_of_nonneg_left _ hm
  refine le_trans (sub_le_sub_left ?_ 1) (Modes.tv_blocks b)
  have hb : Real.sqrt (27/50) ≤ 147/200 := Real.sqrt_le_iff.mpr (by norm_num)
  exact pow_le_pow_left₀ (by positivity) (by linarith) b

/-- Theorem 2. A lower bound for total variation of the nonstationary alignment marginal. -/
theorem alignmentTV (b m : ℕ) (δ : ℝ) (blocks : 1 ≤ b)
    (positive : 0 < δ) (small : δ < 1/2) :
    (1-2*δ)^m/2 * (1 - 2 * Real.exp (-9*(b : ℝ)/200)) ≤
      tv (nonstationaryAlignment b m δ) (stationaryAlignment b) := by
  have hδ : 1-2*δ ∈ Set.Ioo (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
  have hb : 1 ≤ (b : ℝ) := by exact_mod_cast blocks
  refine le_trans ?_ (alignmentTVStrong b m δ small.le)
  apply mul_le_mul_of_nonneg_left _ (div_nonneg (pow_nonneg hδ.1.le m) (by norm_num))
  apply sub_le_sub_left
  calc
    (187/200 : ℝ)^b ≤ Real.exp (-13/200)^b := by
      apply pow_le_pow_left₀ (by norm_num)
      linarith [Real.add_one_le_exp (-13/200)]
    _ = Real.exp ((b : ℝ) * (-13/200)) := (Real.exp_natCast_mul _ _).symm
    _ ≤ Real.exp (-9*(b : ℝ)/200) := Real.exp_le_exp.mpr (by linarith)
    _ ≤ 2 * Real.exp (-9*(b : ℝ)/200) := by linarith [Real.exp_pos (-9*(b : ℝ)/200)]

end Decoding
