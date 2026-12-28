import SymmetricTriples.Algebra

open Set Filter
open scoped Topology

namespace SymmetricTriples

/-- A positive right derivative supplies an improvement in every positive neighbourhood. -/
theorem exists_positive_improvement {f : ℝ → ℝ} {d ε : ℝ}
    (hf : HasDerivAt f d 0) (hd : 0 < d) (hε : 0 < ε) :
    ∃ h, 0 < h ∧ h < ε ∧ f 0 < f h := by
  have hslope : ∀ᶠ h in 𝓝[>] (0 : ℝ), 0 < h⁻¹ * (f h - f 0) := by
    simpa only [zero_add, smul_eq_mul] using
      hf.tendsto_slope_zero_right.eventually (eventually_gt_nhds hd)
  have hsmall : ∀ᶠ h in 𝓝[>] (0 : ℝ), h < ε :=
    (eventually_lt_nhds hε).filter_mono nhdsWithin_le_nhds
  have hpositive : ∀ᶠ h in 𝓝[>] (0 : ℝ), 0 < h := self_mem_nhdsWithin
  obtain ⟨h, hh, hlt, himprove⟩ := (hpositive.and (hsmall.and hslope)).exists
  refine ⟨h, hh, hlt, ?_⟩
  have : 0 < f h - f 0 := pos_of_mul_pos_right himprove (inv_nonneg.mpr hh.le)
  linarith

theorem balanced_factor_derivatives (q s : ℝ) :
    HasDerivAt (fun h : ℝ => sameFactor q (s + h) (s - 2 * h)) 0 0 ∧
    HasDerivAt (fun h : ℝ => cherryFactor q (s + h) (s - 2 * h)) (2 * q * s) 0 ∧
    HasDerivAt (fun h : ℝ => otherFactor q (s + h) (s - 2 * h)) (-q * s) 0 ∧
    HasDerivAt (fun h : ℝ => distinctFactor (s + h) (s - 2 * h)) 0 0 := by
  have ha : HasDerivAt (fun h : ℝ => s + h) 1 0 := by
    convert (hasDerivAt_const (0 : ℝ) s).add (hasDerivAt_id (0 : ℝ)) using 1 <;> (first | rfl | ring)
  have hb : HasDerivAt (fun h : ℝ => s - 2 * h) (-2) 0 := by
    convert (hasDerivAt_const (0 : ℝ) s).sub ((hasDerivAt_id (0 : ℝ)).const_mul 2) using 1 <;> (first | rfl | ring)
  have hx : HasDerivAt (fun h : ℝ => (s + h) ^ 2) (2 * s) 0 := by
    convert ha.pow 2 using 1 <;> ring
  have hy : HasDerivAt (fun h : ℝ => (s + h) * (s - 2 * h)) (-s) 0 := by
    convert ha.mul hb using 1 <;> ring
  have hz : HasDerivAt (fun h : ℝ => (s + h) ^ 2 * (s - 2 * h)) 0 0 := by
    convert hx.mul hb using 1 <;> ring
  constructor
  · convert ((hasDerivAt_const (0 : ℝ) 1).add
      ((hx.add (hy.const_mul 2)).const_mul (q - 1))).add
      (hz.const_mul ((q - 1) * (q - 2))) using 1
    · funext h; dsimp [sameFactor]; ring
    · ring
  constructor
  · convert (((hasDerivAt_const (0 : ℝ) 1).add (hx.const_mul (q - 1))).sub
      (hy.const_mul 2)).sub (hz.const_mul (q - 2)) using 1
    · funext h; dsimp [cherryFactor]; ring
    · ring
  constructor
  · convert (((hasDerivAt_const (0 : ℝ) 1).sub hx).add
      (hy.const_mul (q - 2))).sub (hz.const_mul (q - 2)) using 1
    · funext h; dsimp [otherFactor]; ring
    · ring
  · convert (((hasDerivAt_const (0 : ℝ) 1).sub hx).sub
      (hy.const_mul 2)).add (hz.const_mul 2) using 1
    · funext h; dsimp [distinctFactor]; ring
    · ring

theorem balanced_score_derivative {q s : ℝ} (w : PatternData ℝ)
    (hq : 2 ≤ q) (hs : 0 ≤ s) (hs1 : s < 1) :
    HasDerivAt (fun h : ℝ => score q w .ab (s + h) (s - 2 * h))
      (q * s * (2 * w.ab - w.ac - w.bc) / otherFactor q s s) 0 := by
  have hp : Params s s := ⟨hs, le_rfl, hs1⟩
  have h := factors_positive hq hp
  have hd := balanced_factor_derivatives q s
  have heq : cherryFactor q s s = otherFactor q s s := by
    have := factor_difference q s s
    nlinarith
  have dA := (hd.1.log (by simpa using ne_of_gt h.1)).const_mul w.same
  have dB := (hd.2.1.log (by simpa using ne_of_gt h.2.1)).const_mul w.ab
  have dC := (hd.2.2.1.log (by simpa using ne_of_gt h.2.2.1)).const_mul (w.ac + w.bc)
  have dD := (hd.2.2.2.log (by simpa using ne_of_gt h.2.2.2)).const_mul w.distinct
  convert ((dA.add dB).add dC).add dD using 1
  · rfl
  · simp only [add_zero, mul_zero, sub_zero, zero_div, heq, zero_add]
    ring

theorem interior_star_improves {q s : ℝ} {w : PatternData ℝ}
    (hq : 2 ≤ q) (hs : 0 < s) (hs1 : s < 1)
    (hw : w.ac + w.bc < 2 * w.ab) :
    ∃ a b, Params a b ∧ b < a ∧ score q w .ab s s < score q w .ab a b := by
  have hd := balanced_score_derivative w hq hs.le hs1
  have hq0 : 0 < q := by linarith
  have hc : 0 < otherFactor q s s := (factors_positive hq ⟨hs.le, le_rfl, hs1⟩).2.2.1
  have hdpos : 0 < q * s * (2 * w.ab - w.ac - w.bc) / otherFactor q s s := by
    apply div_pos
    · have : 0 < 2 * w.ab - w.ac - w.bc := by linarith
      positivity
    · exact hc
  let ε : ℝ := min (s / 3) ((1 - s) / 2)
  have hε : 0 < ε := lt_min (by positivity) (by linarith)
  obtain ⟨h, hh, hhε, hbetter⟩ := exists_positive_improvement hd hdpos hε
  have hhs : h < s / 3 := lt_of_lt_of_le hhε (min_le_left _ _)
  have hh1 : h < (1 - s) / 2 := lt_of_lt_of_le hhε (min_le_right _ _)
  refine ⟨s + h, s - 2 * h, ⟨by linarith, by linarith, by linarith⟩,
    by linarith, ?_⟩
  simpa using hbetter

theorem saturated_improves {q : ℝ} {w : PatternData ℝ}
    (hq : 2 ≤ q) (hw : mass w < q * (w.same + w.ab)) :
    ∃ a b, Params a b ∧ b < a ∧ score q w .ab 0 0 < score q w .ab a b := by
  let f : ℝ → ℝ := fun u =>
    (w.same + w.ab) * Real.log (1 + (q - 1) * u) +
      (w.ac + w.bc + w.distinct) * Real.log (1 - u)
  have dA : HasDerivAt (fun u : ℝ => 1 + (q - 1) * u) (q - 1) 0 := by
    convert (hasDerivAt_const (0 : ℝ) 1).add
      ((hasDerivAt_id (0 : ℝ)).const_mul (q - 1)) using 1 <;> (first | rfl | ring)
  have dB : HasDerivAt (fun u : ℝ => 1 - u) (-1) 0 := by
    convert (hasDerivAt_const (0 : ℝ) 1).sub (hasDerivAt_id (0 : ℝ)) using 1 <;> (first | rfl | ring)
  have hd : HasDerivAt f (q * (w.same + w.ab) - mass w) 0 := by
    convert ((dA.log (by norm_num)).const_mul (w.same + w.ab)).add
      ((dB.log (by norm_num)).const_mul (w.ac + w.bc + w.distinct)) using 1 <;>
        simp only [f, mass, mul_zero, add_zero, sub_zero, div_one] <;> ring
  obtain ⟨u, hu, hu1, hbetter⟩ :=
    exists_positive_improvement hd (sub_pos.mpr hw) (by norm_num : (0 : ℝ) < 1)
  have hs : (Real.sqrt u) ^ 2 = u := Real.sq_sqrt hu.le
  have hs0 : 0 ≤ Real.sqrt u := Real.sqrt_nonneg u
  have hspos : 0 < Real.sqrt u := by nlinarith
  have hs1 : Real.sqrt u < 1 := by nlinarith
  have hid : score q w .ab (Real.sqrt u) 0 = f u := by
    dsimp [score, orient, sameFactor, cherryFactor, otherFactor, distinctFactor, f]
    simp only [mul_zero, sub_zero, add_zero, hs]
    ring
  refine ⟨Real.sqrt u, 0, ⟨le_rfl, hs0, hs1⟩, hspos, ?_⟩
  rw [hid, saturated_score]
  simpa [f] using hbetter

end SymmetricTriples
