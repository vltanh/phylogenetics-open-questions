module

public import TransversalSTAR.Coalescent

@[expose] public section
namespace TransversalSTAR

open scoped BigOperators

theorem merger_bounds (k : ℕ) :
    (rootMoments (k+3)).1 ≥ (rootMoments (k+3)).2 ∧
    (rootMoments (k+3)).2 ≥ 1/3 := by
  induction k with
  | zero => norm_num [rootMoments]
  | succ k ih =>
    have h : 0 ≤ (rootMoments (k+3)).1 - (rootMoments (k+3)).2 := sub_nonneg.mpr ih.1
    have hp : 0 ≤ (k : ℝ) := by positivity
    let a := (rootMoments (k+3)).1
    let b := (rootMoments (k+3)).2
    let t := 2 / (((k : ℝ)+4)*((k : ℝ)+3))
    have h0 : 0 ≤ t := by unfold t; positivity
    have h1 : t ≤ 1 := by
      unfold t
      rw [div_le_one (by positivity)]
      nlinarith
    change (rootMoments (k+4)).1 ≥ (rootMoments (k+4)).2 ∧ (rootMoments (k+4)).2 ≥ 1/3
    have he : rootMoments (k+4) = (a + 2 / ((k : ℝ)+4), b + (a-b)*t) := by
      rw [show k+4 = (k+2)+2 by omega, rootMoments]
      change (a + 2 / (((k+2 : ℕ) : ℝ)+2),
        b + (a-b)*2/((((k+2 : ℕ) : ℝ)+2)*(((k+2 : ℕ) : ℝ)+1))) = _
      unfold t
      push_cast
      congr 1 <;> ring
    rw [he]
    change 0 ≤ a-b at h
    have hb : 1/3 ≤ b := ih.2
    have hadd : 0 < 2/((k : ℝ)+4) := by positivity
    constructor
    · change b + (a-b)*t ≤ a + 2 / ((k : ℝ)+4)
      nlinarith [mul_nonneg h (sub_nonneg.mpr h1)]
    · exact hb.trans (le_add_of_nonneg_right (mul_nonneg h h0))

theorem time_factor (k : ℕ) :
    (∏ i ∈ Finset.range k,
      (((i : ℝ)+3)*((i : ℝ)+2))/(((i : ℝ)+4)*((i : ℝ)+1))) =
      3*((k : ℝ)+1)/((k : ℝ)+3) ∧ 3*((k : ℝ)+1)/((k : ℝ)+3) < 3 := by
  constructor
  · induction k with
    | zero => norm_num
    | succ k ih =>
      rw [Finset.prod_range_succ, ih]
      push_cast
      field_simp
      ring
  · rw [div_lt_iff₀ (by positivity)]
    linarith

/-- Conditional depth difference on the event that AB and CD each coalesce
before reaching the ancestral population, and its complementary event. -/
theorem positive_depth_gap {J : Type*} [Fintype J] (p : J → ℝ) (k : J → ℕ)
    (failure bad : J → ℝ) (r x : ℝ)
    (hp : ∀ j, 0 ≤ p j) (hs : ∃ j, 0 < p j)
    (hr : 2 ≤ r) (hx : 0 ≤ x) (hsmall : 4*(3*r+4)*x < 1)
    (hf : ∀ j, 0 ≤ failure j ∧ failure j ≤ 4*x)
    (hb : ∀ j, -(r+1) ≤ bad j) :
    0 < ∑ j, p j * ((1 - failure j) * (rootMoments (k j + 3)).2 + failure j * bad j) := by
  have he (j : J) : 0 < (1 - failure j) * (rootMoments (k j + 3)).2 + failure j * bad j := by
    have hl := (hf j).1
    have hu := (hf j).2
    have hc : 0 ≤ 1 - failure j := by nlinarith
    have h1 := mul_le_mul_of_nonneg_left (merger_bounds (k j)).2 hc
    have h2 := mul_le_mul_of_nonneg_left (hb j) hl
    have h3 := mul_le_mul_of_nonneg_right hu (show 0 ≤ 3*r+4 by linarith)
    linarith
  obtain ⟨j, hj⟩ := hs
  rw [Finset.sum_pos_iff_of_nonneg (fun i _ => mul_nonneg (hp i) (he i).le)]
  exact ⟨j, Finset.mem_univ j, mul_pos hj (he j)⟩

theorem mismatch_from_depth_gap (x r d e : ℝ) (hx : 0 < x) (hlt : x < 1)
    (hd : e < d) :
    ¬∃ w c z : ℝ, w * (2*(r+3-d)) + c = oneDistance x ordinaryPair ∧
      w * (2*(r+3-e)) + c = oneDistance x otherPair ∧
      w * z + c = oneDistance x acrossPair := by
  obtain ⟨heq, hgap⟩ := single_pair_contrasts x
  rintro ⟨w,c,z,h1,h2,h3⟩
  have hw : w * (d-e) = 0 := by linarith
  rw [(mul_eq_zero.mp hw).resolve_right (sub_ne_zero.mpr hd.ne')] at h1 h3
  have hg : 0 < 2 * (1-x) * (x+3) / 3 := by
    have := sub_pos.mpr hlt
    positivity
  linarith

end TransversalSTAR
