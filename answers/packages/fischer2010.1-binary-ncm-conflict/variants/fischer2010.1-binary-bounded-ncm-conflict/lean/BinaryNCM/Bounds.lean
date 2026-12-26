module

public import BinaryNCM.Box
public import BinaryNCM.Certificates

/-! Exact likelihood of the unique MP tree and a feasible competitor.
The upper bounds are for the full continuous box; the lower bounds give explicit
edge vectors. Draft: no compilation has been run. -/

@[expose] public section
namespace BinaryNCM

open scoped BigOperators

set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem cherry_maximum {u : ℝ} (hu : 0 ≤ u) (hh : u ≤ 1 / 2) :
    siteML u 0 (pairChar 0 1) = cherryValue u := by
  apply le_antisymm
  · apply Finset.sup'_le
    intro v _
    exact cherry_corner_upper hu hh v
  · have hv : probability 0 (pairChar 0 1) (corner u 32) = cherryValue u := by
      norm_num [probability, term, transition, pairChar, pattern, tips, leftRate, rightRate, leftActive, rightActive, bit, corner, Nat.testBit_eq_decide_div_mod_eq, Fin.sum_univ_succ, cherryValue] <;> ring
    rw [← hv]
    exact corner_probability_le_siteML u _ _ 32

theorem cross_maximum {u : ℝ} (hu : 0 ≤ u) (hh : u ≤ 1 / 2) :
    siteML u 0 (pairChar 0 2) = crossValue u := by
  apply le_antisymm
  · apply Finset.sup'_le
    intro v _
    exact cross_corner_upper hu hh v
  · have hv : probability 0 (pairChar 0 2) (corner u 5) = crossValue u := by
      norm_num [probability, term, transition, pairChar, pattern, tips, leftRate, rightRate, leftActive, rightActive, bit, corner, Nat.testBit_eq_decide_div_mod_eq, Fin.sum_univ_succ, crossValue] <;> ring
    rw [← hv]
    exact corner_probability_le_siteML u _ _ 5

def swapCherries (p : Params) : Params := ![p 2, p 3, p 0, p 1, p 4, p 6, p 5]

theorem swapCherries_box {u : ℝ} {p : Params} (hp : InBox u p) :
    InBox u (swapCherries p) := by
  intro i
  fin_cases i
  · simpa [swapCherries] using hp 2
  · simpa [swapCherries] using hp 3
  · simpa [swapCherries] using hp 0
  · simpa [swapCherries] using hp 1
  · simpa [swapCherries] using hp 4
  · simpa [swapCherries] using hp 6
  · simpa [swapCherries] using hp 5

theorem swapCherries_probability (p : Params) :
    probability 0 (pattern 3) p = probability 0 (pairChar 0 1) (swapCherries p) := by
  norm_num [probability, term, transition, pairChar, pattern, tips, leftRate, rightRate, leftActive, rightActive, bit, corner, Nat.testBit_eq_decide_div_mod_eq, Fin.sum_univ_succ, swapCherries] <;> ring

def swapRight (p : Params) : Params := ![p 0, p 1, p 3, p 2, p 4, p 5, p 6]

theorem swapRight_box {u : ℝ} {p : Params} (hp : InBox u p) :
    InBox u (swapRight p) := by
  intro i
  fin_cases i
  · simpa [swapRight] using hp 0
  · simpa [swapRight] using hp 1
  · simpa [swapRight] using hp 3
  · simpa [swapRight] using hp 2
  · simpa [swapRight] using hp 4
  · simpa [swapRight] using hp 5
  · simpa [swapRight] using hp 6

theorem swapRight_probability (p : Params) :
    probability 0 (pattern 1) p = probability 0 (pairChar 0 2) (swapRight p) := by
  norm_num [probability, term, transition, pairChar, pattern, tips, leftRate, rightRate, leftActive, rightActive, bit, corner, Nat.testBit_eq_decide_div_mod_eq, Fin.sum_univ_succ, swapRight] <;> ring

def swapBoth (p : Params) : Params := ![p 1, p 0, p 3, p 2, p 4, p 5, p 6]

theorem swapBoth_box {u : ℝ} {p : Params} (hp : InBox u p) :
    InBox u (swapBoth p) := by
  intro i
  fin_cases i
  · simpa [swapBoth] using hp 1
  · simpa [swapBoth] using hp 0
  · simpa [swapBoth] using hp 3
  · simpa [swapBoth] using hp 2
  · simpa [swapBoth] using hp 4
  · simpa [swapBoth] using hp 5
  · simpa [swapBoth] using hp 6

theorem swapBoth_probability (p : Params) :
    probability 0 (pattern 2) p = probability 0 (pairChar 0 2) (swapBoth p) := by
  norm_num [probability, term, transition, pairChar, pattern, tips, leftRate, rightRate, leftActive, rightActive, bit, corner, Nat.testBit_eq_decide_div_mod_eq, Fin.sum_univ_succ, swapBoth] <;> ring

theorem base_ab {u : ℝ} (hu : 0 ≤ u) (hh : u ≤ 1 / 2) :
    siteML u 0 (pattern 0) = cherryValue u := by
  simpa [pattern] using cherry_maximum hu hh

theorem base_cd {u : ℝ} (hu : 0 ≤ u) (hh : u ≤ 1 / 2) :
    siteML u 0 (pattern 3) = cherryValue u := by
  apply le_antisymm
  · apply Finset.sup'_le
    intro v _
    rw [swapCherries_probability]
    have h := (continuous_maximum hu 0 (pairChar 0 1)).1
      (swapCherries (corner u v)) (swapCherries_box (corner_inBox hu v))
    rw [cherry_maximum hu hh] at h
    exact h
  · have hv : probability 0 (pattern 3) (corner u 64) = cherryValue u := by
      norm_num [probability, term, transition, pairChar, pattern, tips, leftRate, rightRate, leftActive, rightActive, bit, corner, Nat.testBit_eq_decide_div_mod_eq, Fin.sum_univ_succ, cherryValue] <;> ring
    rw [← hv]
    exact corner_probability_le_siteML u _ _ 64

theorem base_ad {u : ℝ} (hu : 0 ≤ u) (hh : u ≤ 1 / 2) :
    siteML u 0 (pattern 1) = crossValue u := by
  apply le_antisymm
  · apply Finset.sup'_le
    intro v _
    rw [swapRight_probability]
    have h := (continuous_maximum hu 0 (pairChar 0 2)).1
      (swapRight (corner u v)) (swapRight_box (corner_inBox hu v))
    rw [cross_maximum hu hh] at h
    exact h
  · have hv : probability 0 (pattern 1) (corner u 9) = crossValue u := by
      norm_num [probability, term, transition, pairChar, pattern, tips, leftRate, rightRate, leftActive, rightActive, bit, corner, Nat.testBit_eq_decide_div_mod_eq, Fin.sum_univ_succ, crossValue] <;> ring
    rw [← hv]
    exact corner_probability_le_siteML u _ _ 9

theorem base_bd {u : ℝ} (hu : 0 ≤ u) (hh : u ≤ 1 / 2) :
    siteML u 0 (pattern 2) = crossValue u := by
  apply le_antisymm
  · apply Finset.sup'_le
    intro v _
    rw [swapBoth_probability]
    have h := (continuous_maximum hu 0 (pairChar 0 2)).1
      (swapBoth (corner u v)) (swapBoth_box (corner_inBox hu v))
    rw [cross_maximum hu hh] at h
    exact h
  · have hv : probability 0 (pattern 2) (corner u 10) = crossValue u := by
      norm_num [probability, term, transition, pairChar, pattern, tips, leftRate, rightRate, leftActive, rightActive, bit, corner, Nat.testBit_eq_decide_div_mod_eq, Fin.sum_univ_succ, crossValue] <;> ring
    rw [← hv]
    exact corner_probability_le_siteML u _ _ 10

/-- Theorem 1(b): exact continuous NCM likelihood of the unique MP topology. -/
theorem base_likelihood {u : ℝ} (hu : 0 ≤ u) (hh : u ≤ 1 / 2) (B : ℕ) :
    profile u B 0 = baseLikelihood u B := by
  rw [profile, base_ab hu hh, base_ad hu hh, base_bd hu hh, base_cd hu hh]
  unfold baseLikelihood
  rw [show B + 2 = (B + 1) + 1 by omega, show 2 * B = B + B by omega]
  simp only [pow_add, pow_one]
  ring

theorem alternative_ab_lower (u : ℝ) :
    cherryValue u ≤ siteML u 1 (pattern 0) := by
  have hv : probability 1 (pattern 0) (corner u 32) = cherryValue u := by
    norm_num [probability, term, transition, pairChar, pattern, tips, leftRate, rightRate, leftActive, rightActive, bit, corner, Nat.testBit_eq_decide_div_mod_eq, Fin.sum_univ_succ, cherryValue] <;> ring
  rw [← hv]
  exact corner_probability_le_siteML u _ _ 32

theorem alternative_ad_lower (u : ℝ) :
    singletonValue u ≤ siteML u 1 (pattern 1) := by
  have hv : probability 1 (pattern 1) (corner u 83) = singletonValue u := by
    norm_num [probability, term, transition, pairChar, pattern, tips, leftRate, rightRate, leftActive, rightActive, bit, corner, Nat.testBit_eq_decide_div_mod_eq, Fin.sum_univ_succ, singletonValue] <;> ring
  rw [← hv]
  exact corner_probability_le_siteML u _ _ 83

theorem alternative_bd_lower (u : ℝ) :
    singletonValue u ≤ siteML u 1 (pattern 2) := by
  have hv : probability 1 (pattern 2) (corner u 83) = singletonValue u := by
    norm_num [probability, term, transition, pairChar, pattern, tips, leftRate, rightRate, leftActive, rightActive, bit, corner, Nat.testBit_eq_decide_div_mod_eq, Fin.sum_univ_succ, singletonValue] <;> ring
  rw [← hv]
  exact corner_probability_le_siteML u _ _ 83

theorem alternative_cd_lower (u : ℝ) :
    singletonValue u ≤ siteML u 1 (pattern 3) := by
  have hv : probability 1 (pattern 3) (corner u 60) = singletonValue u := by
    norm_num [probability, term, transition, pairChar, pattern, tips, leftRate, rightRate, leftActive, rightActive, bit, corner, Nat.testBit_eq_decide_div_mod_eq, Fin.sum_univ_succ, singletonValue] <;> ring
  rw [← hv]
  exact corner_probability_le_siteML u _ _ 60

/-- Theorem 1(c): an explicit collection of feasible edge vectors on ab/ce. -/
theorem alternative_likelihood_lower {u : ℝ} (hu : 0 ≤ u) (hh : u ≤ 1 / 2)
    (B : ℕ) : alternativeLower u B ≤ profile u B 1 := by
  have h1 : u ≤ 1 := by linarith
  have hc : 0 ≤ cherryValue u := by unfold cherryValue; positivity
  have hq : 0 ≤ singletonValue u := by unfold singletonValue; positivity
  have hm0 := siteML_nonnegative hu h1 1 (pattern 0)
  have hm1 := siteML_nonnegative hu h1 1 (pattern 1)
  have hm2 := siteML_nonnegative hu h1 1 (pattern 2)
  have hm3 := siteML_nonnegative hu h1 1 (pattern 3)
  have h0 := alternative_ab_lower u
  have ha := alternative_ad_lower u
  have hb := alternative_bd_lower u
  have hd := alternative_cd_lower u
  calc
    alternativeLower u B = cherryValue u ^ (B + 1) * singletonValue u ^ B *
        singletonValue u ^ B * singletonValue u := by
      unfold alternativeLower
      rw [show 2 * B + 1 = B + B + 1 by omega]
      simp only [pow_add, pow_one]
      ring
    _ ≤ profile u B 1 := by
      unfold profile
      gcongr <;> assumption

end BinaryNCM
