import NinjaBioNJ.Defs

set_option autoImplicit false

namespace NinjaBioNJChallenge

open Finset NinjaBioNJ
open scoped BigOperators

/-- BioNJ starts with common distance and variance entries. -/
theorem initial_offset {n : ℕ} (d : Matrix n) (active : Finset (Fin n)) :
    OffsetVariance d d (fun _ => 0) active := by
  intro a _ b _ _
  simp

/-- One offset suffices for all off-diagonal entries involving the new cluster. -/
theorem variance_offset_after_join (w da db la lb sa sb sk vab : ℚ) :
    ReducedVariance w (da + sa + sk) (db + sb + sk) vab =
      ReducedDistance w da db la lb + NewOffset w sa sb la lb vab + sk := by
  unfold ReducedVariance ReducedDistance NewOffset
  ring

/-- Current distance row sums and two offsets give the exact BioNJ numerator. -/
theorem reduced_numerator {n : ℕ} (d v : Matrix n) (s : Row n)
    (active : Finset (Fin n)) (a b : Fin n)
    (ha : a ∈ active) (hb : b ∈ active) (hab : a ≠ b)
    (hoffset : OffsetVariance d v s active)
    (hsymm : d a b = d b a) (hdiag_a : d a a = 0) (hdiag_b : d b b = 0) :
    (∑ k ∈ (active.erase a).erase b, (v b k - v a k)) =
      RowSum active d b - RowSum active d a + ((active.card : ℚ) - 2) * (s b - s a) := by
  let keep := (active.erase a).erase b
  have hb' := Finset.mem_erase.mpr ⟨hab.symm, hb⟩
  have hsub (k : Fin n) (hk : k ∈ keep) : k ∈ active :=
    Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hk)
  have hterm : (∑ k ∈ keep, (v b k - v a k)) =
      ∑ k ∈ keep, (d b k - d a k + (s b - s a)) := by
    apply Finset.sum_congr rfl
    intro k hk
    have hkb := Finset.ne_of_mem_erase hk
    have hka := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hk)
    rw [hoffset b hb k (hsub k hk) hkb.symm, hoffset a ha k (hsub k hk) hka.symm]
    ring
  have hrow (i : Fin n) : RowSum active d i = (∑ k ∈ keep, d i k) + d i b + d i a := by
    unfold RowSum
    rw [Finset.sum_erase_add _ _ hb', Finset.sum_erase_add _ _ ha]
  have hcard : (keep.card : ℚ) + 2 = active.card := by
    have h₁ := Finset.card_erase_add_one ha
    have h₂ := Finset.card_erase_add_one hb'
    have hk : keep.card + 2 = active.card := by
      dsimp [keep]
      omega
    exact_mod_cast hk
  change (∑ k ∈ keep, (v b k - v a k)) = _
  rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
    nsmul_eq_mul, hrow a, hrow b, hdiag_a, hdiag_b, hsymm, ← hcard]
  ring

/-- The one-matrix formula gives the same clipped weight, including the zero fallback. -/
theorem one_matrix_weight (m sa sb xa xb dab vab exactDelta : ℚ)
    (hvar : vab = dab + xa + xb)
    (hdelta : exactDelta = sb - sa + (m-2)*(xb-xa)) :
    BlendWeight m exactDelta vab = BlendWeight m (sb - sa + (m-2)*(xb-xa)) (dab+xa+xb) := by
  rw [hvar, hdelta]

/-- A distance floor and row-sum ceilings give a lower bound on the pair score. -/
theorem distance_filter (m d dmin sa sb ma mb : ℚ) (hm : 2 ≤ m)
    (hd : dmin ≤ d) (ha : sa ≤ ma) (hb : sb ≤ mb) :
    QScore m dmin ma mb ≤ QScore m d sa sb := by
  unfold QScore
  linarith [mul_le_mul_of_nonneg_left hd (sub_nonneg.mpr hm)]

/-- A frozen score rescales by the active-size ratio and adds two row corrections. -/
theorem frozen_score (m m' d sa sb sa' sb' : ℚ) (hm' : 2 < m') :
    QScore m d sa sb =
      ((m - 2) / (m' - 2)) * QScore m' d sa' sb' +
        (((m - 2) / (m' - 2)) * sa' - sa) +
        (((m - 2) / (m' - 2)) * sb' - sb) := by
  unfold QScore
  field_simp [(sub_pos.mpr hm').ne']
  ring

/-- The two smallest distinct corrections bound every surviving pair. -/
theorem two_minimum_corrections {n : ℕ} (active : Finset (Fin n)) (delta : Row n)
    (first second a b : Fin n) (ha : a ∈ active) (hb : b ∈ active) (hab : a ≠ b)
    (hfirst : ∀ i ∈ active, delta first ≤ delta i)
    (hsecond : ∀ i ∈ active, i ≠ first → delta second ≤ delta i) :
    delta first + delta second ≤ delta a + delta b := by
  by_cases haf : a = first
  · subst a
    exact add_le_add_right (hsecond b hb hab.symm) _
  by_cases hbf : b = first
  · subst b
    linarith [hsecond a ha hab]
  · exact add_le_add (hfirst a ha) (hsecond b hb hbf)

/-- Heap and row-correction lower bounds can be combined at a positive scale. -/
theorem frozen_filter (alpha head key lower da db : ℚ) (hα : 0 ≤ alpha)
    (hhead : head ≤ key) (hdelta : lower ≤ da + db) :
    alpha * head + lower ≤ alpha * key + da + db := by
  linarith [mul_le_mul_of_nonneg_left hhead hα]

/-- The scores of the metric witness give a strict false stop with the maximum. -/
theorem maximum_filter_counterexample :
    (-149 : ℚ) > -3293 / 22 ∧ (-3293 / 22 : ℚ) > -6669 / 44 := by
  norm_num

/-- The witness's first pair has the stated weight, and its surviving old key attains the
stated score after reduction. -/
theorem witness_merge_scores :
    let d : Matrix 6 :=
      ![![0,36,24,21,31,27], ![36,0,34,29,22,40], ![24,34,0,40,37,33],
        ![21,29,40,0,35,38], ![31,22,37,35,0,32], ![27,40,33,38,32,0]]
    let rows := RowSum Finset.univ d
    let w := BlendWeight 6 (rows 4 - rows 1) (d 1 4)
    let la := (d 1 4 + (rows 1 - rows 4) / 4) / 2
    let lb := d 1 4 - la
    let updated : Row 6 := fun k =>
      rows k - d k 1 - d k 4 + ReducedDistance w (d 1 k) (d 4 k) la lb
    w = 21 / 44 ∧ QScore 6 (d 0 3) (rows 0) (rows 3) = -218 ∧
      QScore 5 (d 0 3) (updated 0) (updated 3) = -6669 / 44 := by
  norm_num [RowSum, Fin.sum_univ_succ, BlendWeight, QScore, ReducedDistance]


end NinjaBioNJChallenge
