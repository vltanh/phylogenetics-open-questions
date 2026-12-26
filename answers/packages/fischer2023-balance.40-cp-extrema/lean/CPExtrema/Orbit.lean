module
public import CPExtrema.Defs
public noncomputable section
namespace CPExtrema
open Filter Topology
open scoped BigOperators

private theorem h_self_le (a : ℝ) : a ≤ H a := by
  unfold H c
  nlinarith [sq_nonneg (a - 1/2)]

private theorem iterate_ge (a : ℝ) (j : ℕ) : a ≤ (H^[j]) a := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Function.iterate_succ_apply']
    exact ih.trans (h_self_le _)

private def logTerm (a : ℝ) (j : ℕ) : ℝ :=
  (2:ℝ)⁻¹^(j+1) * Real.log (1+c / ((H^[j]) a)^2)

private theorem logTerm_nonneg (a : ℝ) (j : ℕ) :
    0 ≤ logTerm a j := by
  unfold logTerm
  apply mul_nonneg (by positivity)
  exact Real.log_nonneg (le_add_of_nonneg_right (by unfold c; positivity))

private theorem logTerm_summable {a : ℝ} (ha : 3/4 ≤ a) : Summable (logTerm a) := by
  have ha' : 0 < a := by linarith
  have hc : 0 < c := by norm_num [c]
  have hgeom := (summable_geometric_of_lt_one (r := (2:ℝ)⁻¹)
    (by norm_num) (by norm_num)).mul_right ((2:ℝ)⁻¹ * c / a^2)
  refine Summable.of_nonneg_of_le (logTerm_nonneg a) ?_ hgeom
  intro j
  have hj := iterate_ge a j
  have hj' := ha'.trans_le hj
  have hsq := pow_le_pow_left₀ ha'.le hj 2
  have hlog : Real.log (1+c / ((H^[j]) a)^2) ≤ c / a^2 := calc
    _ ≤ c / ((H^[j]) a)^2 := by
      have hpos : 0 < 1+c / ((H^[j]) a)^2 := by positivity
      linarith only [Real.log_le_sub_one_of_pos hpos]
    _ ≤ _ := div_le_div_of_nonneg_left hc.le (by positivity) hsq
  calc
    logTerm a j ≤ (2:ℝ)⁻¹^(j+1) * (c / a^2) :=
      mul_le_mul_of_nonneg_left hlog (by positivity)
    _ = _ := by rw [pow_succ]; ring

private theorem logarithm_identity {a : ℝ} (ha : 0 < a) :
    Real.log (H a) = 2 * Real.log a + Real.log (1+c / a^2) := by
  have hc : 0 < c := by norm_num [c]
  have hpos : 0 < 1+c / a^2 := by positivity
  have hH : H a = a^2 * (1+c/a^2) := by
    unfold H
    field_simp
  rw [hH, Real.log_mul (by positivity) hpos.ne', Real.log_pow]
  norm_num

private theorem logarithm_telescopes {a : ℝ} (ha : 3/4 ≤ a) (j : ℕ) :
    (2:ℝ)⁻¹^j * Real.log ((H^[j]) a) =
      Real.log a + ∑ i ∈ Finset.range j, logTerm a i := by
  induction j with
  | zero => simp
  | succ j ih =>
    have hp : 0 < (H^[j]) a := by linarith [ha.trans (iterate_ge a j)]
    rw [Function.iterate_succ_apply', logarithm_identity hp, Finset.sum_range_succ, ← add_assoc,
      ← ih, pow_succ]
    unfold logTerm
    ring

private theorem escape_tendsto {a : ℝ} (ha : 3/4 ≤ a) :
    Tendsto (fun k : ℕ => ((H^[k]) a)^((2:ℝ)⁻¹^k)) atTop (𝓝 (coordinate a)) := by
  have hs := (logTerm_summable ha).hasSum.tendsto_sum_nat
  have hsum : Tendsto (fun n : ℕ => Real.log a + ∑ i ∈ Finset.range n, logTerm a i)
      atTop (𝓝 (Real.log a + ∑' i, logTerm a i)) := tendsto_const_nhds.add hs
  have ht := Real.continuous_exp.continuousAt.tendsto.comp hsum
  unfold coordinate
  refine ht.congr' (Eventually.of_forall fun j => ?_)
  have hp : 0 < (H^[j]) a := by linarith [ha.trans (iterate_ge a j)]
  change Real.exp (Real.log a + ∑ i ∈ Finset.range j, logTerm a i) =
    ((H^[j]) a)^((2:ℝ)⁻¹^j)
  rw [← logarithm_telescopes ha j, Real.rpow_def_of_pos hp, mul_comm]

/-- The normalized quadratic orbit converges and its coordinate conjugates the update to squaring. -/
theorem escapeLimit (x : ℝ) (hx : 3/4≤x) :
    Tendsto (fun k : ℕ => ((H^[k]) x)^((2:ℝ)⁻¹^k)) atTop (𝓝 (coordinate x)) ∧
    coordinate (H x)=(coordinate x)^2 := by
  refine ⟨escape_tendsto hx, ?_⟩
  have hf := escape_tendsto (hx.trans (h_self_le x))
  have hg := (tendsto_add_atTop_iff_nat 1).mpr (escape_tendsto hx)
  refine tendsto_nhds_unique hf ((hg.pow 2).congr' (Eventually.of_forall fun j => ?_))
  have hp : 0 ≤ (H^[j+1]) x := by linarith [hx.trans (iterate_ge x (j+1))]
  change (((H^[j+1]) x)^((2:ℝ)⁻¹^(j+1)))^2 = ((H^[j]) (H x))^((2:ℝ)⁻¹^j)
  rw [← Function.iterate_succ_apply H j x, ← Real.rpow_natCast _ 2, ← Real.rpow_mul hp]
  congr 1
  push_cast
  rw [pow_succ]
  ring

private theorem coordinate_gt_self {a : ℝ} (ha : 3/4 ≤ a) : a < coordinate a := by
  have ha' : 0 < a := by linarith
  have hc : 0 < c := by norm_num [c]
  have h0 : 0 < logTerm a 0 := by
    unfold logTerm
    simp only [Function.iterate_zero, id_eq]
    exact mul_pos (by positivity) (Real.log_pos (lt_add_of_pos_right _ (by positivity)))
  have hsum := (logTerm_summable ha).tsum_pos (logTerm_nonneg a) 0 h0
  unfold coordinate
  calc
    a = Real.exp (Real.log a) := (Real.exp_log ha').symm
    _ < _ := Real.exp_lt_exp.mpr (lt_add_of_pos_right _ hsum)

private theorem iterate_shift_le {a d : ℝ} (ha : 3/4 ≤ a) (hd : 0 ≤ d)
    (h : c ≤ d*(2*a-1)+d^2) (j : ℕ) : (H^[j]) a+d ≤ (a+d)^(2^j : ℕ) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Function.iterate_succ_apply', pow_succ (2:ℕ), pow_mul]
    have hj : a ≤ (H^[j]) a := iterate_ge a j
    have hnonneg : 0 ≤ (H^[j]) a+d := by linarith
    have hh : H ((H^[j]) a)+d ≤ ((H^[j]) a+d)^2 := by
      change ((H^[j]) a)^2+c+d ≤ ((H^[j]) a+d)^2
      nlinarith [mul_nonneg hd (sub_nonneg.mpr hj)]
    exact hh.trans (pow_le_pow_left₀ hnonneg ih 2)

/-- Shifted-squaring comparison for the normalized orbit. -/
theorem coordinate_shift_le {a d : ℝ} (ha : 3/4 ≤ a) (hd : 0 ≤ d)
    (h : c ≤ d*(2*a-1)+d^2) : coordinate a ≤ a+d := by
  apply le_of_tendsto (escape_tendsto ha)
  refine Eventually.of_forall fun j => ?_
  have hp : 0 ≤ (H^[j]) a := by linarith [ha.trans (iterate_ge a j)]
  have hx : 0 ≤ a+d := by linarith
  have hle : (H^[j]) a ≤ (a+d)^(2^j : ℕ) :=
    (le_add_of_nonneg_right hd).trans (iterate_shift_le ha hd h j)
  calc
    _ ≤ ((a+d)^(2^j : ℕ))^((2:ℝ)⁻¹^j) := Real.rpow_le_rpow hp hle (by positivity)
    _ = a+d := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hx, Nat.cast_pow, Nat.cast_ofNat, inv_pow]
      rw [mul_inv_cancel₀ (by positivity), Real.rpow_one]

/-- The strict gap needed for the all-index floor identities. -/
theorem roundingGap (x : ℝ) (hx : x=3/4 ∨ 5/4≤x) :
    x<coordinate x ∧ coordinate x<x+1/2 := by
  have h : 3/4 ≤ x := by rcases hx with rfl | h; linarith; linarith
  refine ⟨coordinate_gt_self h, ?_⟩
  rcases hx with rfl | hx
  · have hstep : H (3/4) = 5/4 := by norm_num [H,c]
    have hstep' : H (5/4) = 9/4 := by norm_num [H,c]
    have hpow : coordinate (9/4) = coordinate (3/4)^4 := by
      rw [← hstep', (escapeLimit _ (by norm_num : (3:ℝ)/4 ≤ 5/4)).2, ← hstep,
        (escapeLimit _ (le_refl ((3:ℝ)/4))).2]
      ring
    have hcompare : coordinate (9/4) ≤ 9/4+3/16 :=
      coordinate_shift_le (by norm_num) (by norm_num) (by norm_num [c])
    have hstrict : (coordinate (3/4))^4 < ((3:ℝ)/4+1/2)^4 := by
      rw [← hpow]
      exact hcompare.trans_lt (by norm_num)
    exact lt_of_pow_lt_pow_left₀ 4 (by norm_num) hstrict
  · let d := c/(2*x-1)
    have hc : 0 < c := by norm_num [c]
    have hd : 0 < d := by
      exact div_pos hc (by linarith)
    have hprod : d*(2*x-1) = c := by
      dsimp [d]
      field_simp [show 2*x-1 ≠ 0 by linarith]
    have hdlt : d < 1/2 := by
      dsimp [d]
      apply (div_lt_iff₀ (by linarith)).2
      unfold c
      linarith
    have hcond : c ≤ d*(2*x-1)+d^2 := by
      rw [hprod]
      exact le_add_of_nonneg_right (sq_nonneg d)
    exact (coordinate_shift_le h hd.le hcond).trans_lt (by linarith)
private theorem coordinate_delta_le (x : ℝ) (hx : 3/4 ≤ x) :
    coordinate x-x ≤ c/(2*x-1) := by
  have hb : 0 < 2*x-1 := by linarith
  let d := c/(2*x-1)
  have hd : 0 ≤ d := by dsimp [d]; unfold c; positivity
  have hprod : d*(2*x-1)=c := by dsimp [d]; exact div_mul_cancel₀ _ hb.ne'
  have hcond : c ≤ d*(2*x-1)+d^2 := by
    rw [hprod]
    exact le_add_of_nonneg_right (sq_nonneg d)
  linarith [coordinate_shift_le hx hd hcond]

/-- The squared-coordinate identity gives an explicit bound on the inverse correction. -/
theorem coordinate_inverse_error (x : ℝ) (hx : 2 ≤ x) :
    0 ≤ coordinate x-x-c/(2*coordinate x) ∧
      coordinate x-x-c/(2*coordinate x) ≤ 4/(coordinate x)^3 := by
  let z := coordinate x
  let δ := z-x
  let ε := coordinate (H x)-H x
  have hx0 : 0 < x := by linarith
  have hx2 : 0 < x^2 := by positivity
  have hx3 : 3/4 ≤ x := by linarith
  have hc0 : 0 ≤ c := by norm_num [c]
  have hc1 : c ≤ 1 := by norm_num [c]
  have hz : x ≤ z := (coordinate_gt_self hx3).le
  have hz0 : 0 < z := hx0.trans_le hz
  have hz2 : 0 < z^2 := by positivity
  have hz3 : 0 < z^3 := by positivity
  have hdelta0 : 0 ≤ δ := sub_nonneg.mpr hz
  have hdelta : δ ≤ 1/x := calc
    δ ≤ c/(2*x-1) := coordinate_delta_le _ hx3
    _ ≤ c/x := div_le_div_of_nonneg_left hc0 hx0 (by linarith)
    _ ≤ _ := div_le_div_of_nonneg_right hc1 hx0.le
  have hHx : 3/4 ≤ H x := by unfold H c; nlinarith [sq_nonneg (x-1)]
  have heps0 : 0 ≤ ε := sub_nonneg.mpr (coordinate_gt_self hHx).le
  have heps : ε ≤ 1/x^2 := calc
    ε ≤ c/(2*H x-1) := coordinate_delta_le _ hHx
    _ ≤ c/x^2 := div_le_div_of_nonneg_left hc0 hx2 (by unfold H c; nlinarith [sq_nonneg (x-1)])
    _ ≤ _ := div_le_div_of_nonneg_right hc1 hx2.le
  have hidentity : z^2 = x^2+c+ε := by
    change (coordinate x)^2 = _
    rw [← (escapeLimit x hx3).2]
    dsimp [ε]
    change coordinate (H x) = x^2+c+(coordinate (H x)-(x^2+c))
    ring
  have herr : δ-c/(2*z) = (ε+δ^2)/(2*z) := by
    field_simp [show z ≠ 0 from hz0.ne']
    dsimp only [δ]
    nlinarith [hidentity]
  have hδ2 : δ^2 ≤ 1/x^2 := by
    convert pow_le_pow_left₀ hdelta0 hdelta 2 using 1
    rw [div_pow,one_pow]
  have hx_inv : 1/x ≤ x := (div_le_iff₀ hx0).mpr (by nlinarith [sq_nonneg (x-1)])
  have hzupper : z ≤ 2*x := by
    have hδ := hdelta.trans hx_inv
    dsimp only [δ] at hδ
    linarith
  have hratio : 2/x^2 ≤ 8/z^2 := by
    apply (div_le_div_iff₀ hx2 hz2).mpr
    nlinarith [pow_le_pow_left₀ hz0.le hzupper 2]
  change 0 ≤ δ-c/(2*z) ∧ δ-c/(2*z) ≤ 4/z^3
  rw [herr]
  refine ⟨by positivity, ?_⟩
  apply (div_le_iff₀ (by positivity : 0 < 2*z)).mpr
  calc
    ε+δ^2 ≤ 1/x^2+1/x^2 := add_le_add heps hδ2
    _ = 2/x^2 := by ring
    _ ≤ 8/z^2 := hratio
    _ = 4/z^3*(2*z) := by field_simp; ring

end CPExtrema
