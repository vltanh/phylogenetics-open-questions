module

public import SplitTest.SiteDefs

@[expose] public section

noncomputable section
namespace SplitTest
open Finset
open scoped Classical BigOperators

variable {x y z r u : ℝ} {T : Type} {p v : Table T}

theorem clip_unit (x : ℝ) : clip x ∈ Set.Icc 0 1 :=
  ⟨le_max_left _ _,max_le zero_le_one (min_le_left _ _)⟩

theorem clip_upper (h : x ≤ y) (k : 0 ≤ y) : clip x ≤ y :=
  max_le k ((min_le_right _ _).trans h)

theorem clip_lower (h : y ≤ x) (k : y ≤ 1) : y ≤ clip x :=
  le_max_of_le_right (le_min k h)

theorem clipped_interval (h : y ∈ Set.Icc 0 1) (near : |x-y| ≤ r) :
    clip (x-r) ≤ y ∧ y ≤ clip (x+r) := by
  obtain ⟨a,b⟩ := abs_le.mp near
  exact ⟨clip_upper (by linarith) h.1,clip_lower (by linarith) h.2⟩

theorem covered (h : UnitTable p) (tie : Ties p) (r : ℝ)
    (near : ∀ a b, |v a b - p a b| ≤ r) (a b c d : T) (dist : Four a b c d) :
    ¬ Separates v r a b c d := by
  have lo (i j k l : T) : bottom v r i j * bottom v r k l ≤ p i j * p k l :=
    mul_le_mul (clipped_interval (h i j) (near i j)).1
      (clipped_interval (h k l) (near k l)).1 (clip_unit _).1 (h i j).1
  have hi : p a b * p c d ≤ top v r a b * top v r c d :=
    mul_le_mul (clipped_interval (h a b) (near a b)).2
      (clipped_interval (h c d) (near c d)).2 (h c d).1 (clip_unit _).1
  rintro ⟨s,t⟩
  exact (tie a b c d dist).elim
    (fun q => s.not_ge ((lo a c b d).trans (q.trans hi)))
    (fun q => t.not_ge ((lo a d b c).trans (q.trans hi)))

theorem move_product {w : ℝ} (hx : x ∈ Set.Icc 0 1) (hw : w ∈ Set.Icc 0 1)
    (hi : x ≤ z + r) (hj : y ≤ w + r) (hr : 0 ≤ r) : x*y ≤ z*w + 2*r := by
  have h1 := mul_le_mul_of_nonneg_left hj hx.1
  have h2 := mul_le_mul_of_nonneg_right hi hw.1
  nlinarith [mul_le_mul_of_nonneg_right hx.2 hr,mul_le_mul_of_nonneg_right hw.2 hr]

theorem definitely_separated (h : UnitTable p) {a b c d : T} {δ : ℝ} (gap : Margin p a b c d δ)
    (hr : 0 ≤ r) (hu : 0 ≤ u) (large : 4 * (r+u) < δ)
    (ab : |v a b - p a b| ≤ u) (cd : |v c d - p c d| ≤ u)
    (ac : |v a c - p a c| ≤ u) (bd : |v b d - p b d| ≤ u)
    (ad : |v a d - p a d| ≤ u) (bc : |v b c - p b c| ≤ u) :
    Separates v r a b c d := by
  have upper (i j : T) (m : |v i j - p i j| ≤ u) : top v r i j ≤ p i j + (r+u) :=
    clip_upper (by linarith [(abs_le.mp m).2]) (by linarith [(h i j).1])
  have lower (i j : T) (m : |v i j - p i j| ≤ u) : p i j ≤ bottom v r i j + (r+u) := by
    rw [← sub_le_iff_le_add]
    exact clip_lower (by linarith [(abs_le.mp m).1]) (by linarith [(h i j).2])
  have hi := move_product (clip_unit (v a b+r)) (h c d) (upper a b ab) (upper c d cd) (by linarith)
  have eq (i j k l : T) (m : |v i j - p i j| ≤ u) (n : |v k l - p k l| ≤ u)
      (g : p a b * p c d + δ ≤ p i j * p k l) :
      top v r a b * top v r c d < bottom v r i j * bottom v r k l := by
    have t := move_product (h i j) (clip_unit (v k l-r)) (lower i j m) (lower k l n) (by linarith)
    unfold top bottom at *
    linarith
  exact ⟨eq _ _ _ _ ac bd gap.2.1,eq _ _ _ _ ad bc gap.2.2⟩

end SplitTest
