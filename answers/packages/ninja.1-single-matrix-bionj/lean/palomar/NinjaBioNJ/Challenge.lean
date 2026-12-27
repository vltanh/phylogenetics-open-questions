import NinjaBioNJ.Defs

set_option autoImplicit false

namespace NinjaBioNJChallenge

open NinjaBioNJ

theorem initial_offset {n : ℕ} (d : Matrix n) (active : Finset (Fin n)) :
    OffsetVariance d d (fun _ => 0) active := by
  sorry

theorem variance_offset_after_join (w da db la lb sa sb sk vab : ℚ) :
    ReducedVariance w (da + sa + sk) (db + sb + sk) vab =
      ReducedDistance w da db la lb + NewOffset w sa sb la lb vab + sk := by
  sorry

theorem reduced_numerator {n : ℕ} (d v : Matrix n) (s : Row n)
    (active : Finset (Fin n)) (a b : Fin n)
    (ha : a ∈ active) (hb : b ∈ active) (hab : a ≠ b)
    (hoffset : OffsetVariance d v s active)
    (hsymm : d a b = d b a) (hdiag_a : d a a = 0) (hdiag_b : d b b = 0) :
    (∑ k ∈ (active.erase a).erase b, (v b k - v a k)) =
      RowSum active d b - RowSum active d a + ((active.card : ℚ) - 2) * (s b - s a) := by
  sorry

theorem one_matrix_weight (m sa sb xa xb dab vab exactDelta : ℚ)
    (hvar : vab = dab + xa + xb)
    (hdelta : exactDelta = sb - sa + (m-2)*(xb-xa)) :
    BlendWeight m exactDelta vab = BlendWeight m (sb - sa + (m-2)*(xb-xa)) (dab+xa+xb) := by
  sorry

theorem distance_filter (m d dmin sa sb ma mb : ℚ) (hm : 2 ≤ m)
    (hd : dmin ≤ d) (ha : sa ≤ ma) (hb : sb ≤ mb) :
    QScore m dmin ma mb ≤ QScore m d sa sb := by
  sorry

theorem frozen_score (m m' d sa sb sa' sb' : ℚ) (hm' : 2 < m') :
    QScore m d sa sb =
      ((m - 2) / (m' - 2)) * QScore m' d sa' sb' +
        (((m - 2) / (m' - 2)) * sa' - sa) +
        (((m - 2) / (m' - 2)) * sb' - sb) := by
  sorry

theorem two_minimum_corrections {n : ℕ} (active : Finset (Fin n)) (delta : Row n)
    (first second a b : Fin n) (ha : a ∈ active) (hb : b ∈ active) (hab : a ≠ b)
    (hfirst : ∀ i ∈ active, delta first ≤ delta i)
    (hsecond : ∀ i ∈ active, i ≠ first → delta second ≤ delta i) :
    delta first + delta second ≤ delta a + delta b := by
  sorry

theorem frozen_filter (alpha head key lower da db : ℚ) (hα : 0 ≤ alpha)
    (hhead : head ≤ key) (hdelta : lower ≤ da + db) :
    alpha * head + lower ≤ alpha * key + da + db := by
  sorry

theorem maximum_filter_counterexample :
    (-149 : ℚ) > -3293 / 22 ∧ (-3293 / 22 : ℚ) > -6669 / 44 := by
  sorry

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
  sorry

end NinjaBioNJChallenge
