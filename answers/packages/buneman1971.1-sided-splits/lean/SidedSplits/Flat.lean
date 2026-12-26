module
public import SidedSplits.Intervals
public import SidedSplits.Orientation
import Mathlib.Tactic
@[expose] public noncomputable section
namespace SidedSplits
open Finset
open scoped Classical

variable {X : Type} [DecidableEq X] [Fintype X]

omit [DecidableEq X] [Fintype X] in
private lemma ultra_zero_column {D : Dissimilarity X} (hD : IsDissimilarity D)
    (hu : Ultra D) {b c : X} (hbc : D b c = 0) (z : X) : D z b = D z c := by
  apply le_antisymm
  · exact (hu z b c).trans (max_le le_rfl (hbc.trans_le (hD.1 z c)))
  exact (hu z c b).trans (max_le le_rfl ((hD.2.2 c b).trans hbc |>.trans_le (hD.1 z b)))

/-- A positive contrast across the side rules out zero cross distances.
Flatness then makes the cross distances constant, and farthest points
from the anchors realize both within-side diameters. -/
theorem flat_lower {D : Dissimilarity X} (hD : IsDissimilarity D) (hu : Ultra D)
    (hf : Flat D) (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (x y : X) (A : Finset X)
    (hx : x ∈ A) (hy : y ∉ A) (r : ℝ) (hr : 0 < r)
    (h : ∀ b ∈ A, ∀ c ∉ A, r ≤ contrast D t x b c y) :
    r ≤ sideWeight univ D t A ∧ r ≤ gapWeight univ D t A := by
  have proper : ProperSide univ A :=
    ⟨subset_univ _,⟨x,hx⟩,⟨y,mem_sdiff.mpr ⟨mem_univ _,hy⟩⟩⟩
  have pos (b : X) (hb : b ∈ A) (c : X) (hc : c ∉ A) : 0 < D b c := by
    refine (hD.1 b c).lt_of_ne ?_
    intro e
    have eq := ultra_zero_column hD hu e.symm
    have bound := h b hb c hc
    rw [contrast,eq x,hD.2.2 b y,hD.2.2 c y,eq y,sub_self,sub_self,mul_zero,
      mul_zero,add_zero] at bound
    exact hr.not_ge bound
  have cross (a : X) (ha : a ∈ A) (c : X) (hc : c ∈ univ \ A) : D a c = D x y := by
    have ay := pos a ha y hy
    rw [hf a c y (pos a ha c (mem_sdiff.mp hc).2) ay,hD.2.2 a y,hD.2.2 x y]
    exact hf y a x (ay.trans_eq (hD.2.2 a y)) ((pos x hx y hy).trans_eq (hD.2.2 x y))
  obtain ⟨u,huA,huMax⟩ := exists_max_image A (D x) proper.2.1
  obtain ⟨v,hvA,hvMax⟩ := exists_max_image (univ \ A) (fun z => D z y) proper.2.2
  have inside (a : X) (ha : a ∈ A) (b : X) (hb : b ∈ A) : D a b ≤ D x u := by
    apply (hu a b x).trans
    rw [hD.2.2 a x,hD.2.2 b x]
    exact max_le (huMax a ha) (huMax b hb)
  have outside (c : X) (hc : c ∈ univ \ A) (d : X) (hd : d ∈ univ \ A) :
      D c d ≤ D v y :=
    (hu c d y).trans (max_le (hvMax c hc) (hvMax d hd))
  have lower (s : ℝ) (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
      contrast D s x u v y ≤ score univ D s A := by
    apply le_score proper
    intro a ha b hb c hc d hd
    unfold contrast
    rw [cross x hx v hvA,cross u huA y (mem_sdiff.mpr ⟨mem_univ _,hy⟩),
      cross a ha c hc,cross b hb d hd]
    exact add_le_add (mul_le_mul_of_nonneg_left (sub_le_sub_left (inside a ha b hb) _)
      (by positivity)) (mul_le_mul_of_nonneg_left (sub_le_sub_left (outside c hc d hd) _)
      (div_nonneg (sub_nonneg.mpr hs1) (by norm_num)))
  have gap : D x v - D x u ≤ globalGap univ D A := by
    apply le_gap proper
    intro a ha b hb c hc d hd
    rw [cross x hx v hvA,cross a ha c hc]
    exact sub_le_sub_left (inside b hb d hd) _
  have anchor := h u huA v (mem_sdiff.mp hvA).2
  rw [sideWeight,gapWeight,ite_eq_left proper,ite_eq_left proper]
  refine ⟨le_max_of_le_right (anchor.trans (lower t ht0 ht1)),le_max_of_le_right ?_⟩
  calc
    r ≤ contrast D t x u v y := anchor
    _ = (1-t) * contrast D 0 x u v y + t * (D x v - D x u) := by unfold contrast; ring
    _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left (lower 0 le_rfl zero_le_one)
      (sub_nonneg.mpr ht1)) (mul_le_mul_of_nonneg_left gap ht0)

end SidedSplits
