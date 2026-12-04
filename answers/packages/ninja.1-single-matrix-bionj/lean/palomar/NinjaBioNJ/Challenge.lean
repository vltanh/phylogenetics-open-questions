import Mathlib

namespace NinjaBioNJ

open Finset
open scoped BigOperators

abbrev Matrix (n : ℕ) := Fin n → Fin n → ℚ
abbrev Row (n : ℕ) := Fin n → ℚ

def RowSum {n : ℕ} (active : Finset (Fin n)) (d : Matrix n) (a : Fin n) : ℚ :=
  ∑ k ∈ active, d a k

def OffsetVariance {n : ℕ} (d v : Matrix n) (s : Row n)
    (active : Finset (Fin n)) : Prop :=
  ∀ a ∈ active, ∀ b ∈ active, a ≠ b → v a b = d a b + s a + s b

def QScore (m d sa sb : ℚ) : ℚ := (m - 2) * d - sa - sb

def ReducedDistance (w da db la lb : ℚ) : ℚ :=
  w * (da - la) + (1 - w) * (db - lb)

def ReducedVariance (w va vb vab : ℚ) : ℚ :=
  w * va + (1 - w) * vb - w * (1 - w) * vab

def NewOffset (w sa sb la lb vab : ℚ) : ℚ :=
  w * (sa + la) + (1 - w) * (sb + lb) - w * (1 - w) * vab

def BlendWeight (m delta vab : ℚ) : ℚ :=
  if vab = 0 then 1 / 2
  else max 0 (min 1 (1 / 2 + delta / (2 * (m - 2) * vab)))

end NinjaBioNJ

namespace NinjaBioNJ

open Finset
open scoped BigOperators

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

theorem frozen_filter (alpha head key lower da db : ℚ) (hα : 0 ≤ alpha)
    (hhead : head ≤ key) (hdelta : lower ≤ da + db) :
    alpha * head + lower ≤ alpha * key + da + db := by
  sorry

theorem maximum_filter_counterexample :
    (-149 : ℚ) > -3293 / 22 ∧ (-3293 / 22 : ℚ) > -6669 / 44 := by
  sorry

end NinjaBioNJ
