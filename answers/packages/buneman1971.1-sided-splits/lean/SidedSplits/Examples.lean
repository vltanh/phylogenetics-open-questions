module
public import SidedSplits.Core
import Mathlib.Tactic
@[expose] public noncomputable section
namespace SidedSplits
open Finset
open scoped Classical

/-- With constant cross distances, the contrast is minimized by the
largest within-side distances. -/
private lemma constant_cross_score {X : Type} [Fintype X] [DecidableEq X]
    (D : Dissimilarity X) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (A B : Finset X) (hB : univ \ A = B) (a b c d : X)
    (hab : a ∈ A ∧ b ∈ A) (hcd : c ∈ B ∧ d ∈ B)
    (m : ℝ) (cross : ∀ x ∈ A, ∀ y ∈ B, D x y = m)
    (left : ∀ x ∈ A, ∀ y ∈ A, D x y ≤ D a b)
    (right : ∀ x ∈ B, ∀ y ∈ B, D x y ≤ D c d) :
    score univ D t A = contrast D t a b c d := by
  rw [score,hB]
  refine IsLeast.csInf_eq ⟨⟨a,b,c,d,hab.1,hab.2,hcd.1,hcd.2,rfl⟩,?_⟩
  rintro _ ⟨i,j,k,l,hi,hj,hk,hl,rfl⟩
  rw [contrast,contrast,cross a hab.1 c hcd.1,cross b hab.2 d hcd.2,
    cross i hi k hk,cross j hj l hl]
  refine add_le_add (mul_le_mul_of_nonneg_left (sub_le_sub_left (left i hi j hj) _) ?_)
    (mul_le_mul_of_nonneg_left (sub_le_sub_left (right k hk l hl) _) ?_)
  · positivity
  exact div_nonneg (sub_nonneg.mpr ht1) (by norm_num)

/-- Proposition 3, the internal split from a weighted star. -/
theorem weighted_star_example (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    score Finset.univ weightedStar t ({0, 1} : Finset (Fin 4)) = 2 * t ∧
    score Finset.univ weightedStar t ({2, 3} : Finset (Fin 4)) = -2 * t := by
  have left : ∀ x ∈ ({0,1} : Finset (Fin 4)), ∀ y ∈ ({0,1} : Finset (Fin 4)),
      weightedStar x y ≤ weightedStar 0 1 := by
    simp [weightedStar]
  have right : ∀ x ∈ ({2,3} : Finset (Fin 4)), ∀ y ∈ ({2,3} : Finset (Fin 4)),
      weightedStar x y ≤ weightedStar 2 3 := by
    simp [weightedStar]
  constructor
  · rw [constant_cross_score weightedStar ht0 ht1 {0,1} {2,3} (by decide)
      0 1 2 3 (by decide) (by decide) 4 (by norm_num [weightedStar]) left right]
    norm_num [contrast,weightedStar]
    ring
  rw [constant_cross_score weightedStar ht0 ht1 {2,3} {0,1} (by decide)
    2 3 0 1 (by decide) (by decide) 4 (by norm_num [weightedStar]) right left]
  norm_num [contrast,weightedStar]
  ring

private lemma equilateral_side (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t < 1)
    (i j : Fin 3) (hi : i ≠ 0) (hj : j ≠ 0) (hij : i ≠ j)
    (hB : univ \ ({0,i} : Finset (Fin 3)) = {j}) :
    sideWeight univ equilateral t ({0,i} : Finset (Fin 3)) = (1-t)/2 := by
  have proper : ProperSide univ ({0,i} : Finset (Fin 3)) :=
    ⟨subset_univ _,by simp,by simp [hB]⟩
  have h : score univ equilateral t {0,i} = (1-t)/2 := by
    rw [constant_cross_score equilateral ht0 ht1.le {0,i} {j} hB 0 i j j
      (by simp) (by simp) 1]
    · simp [contrast,equilateral,Ne.symm hi,Ne.symm hj,hij]
    · simp [equilateral,Ne.symm hj,hij]
    · simp [equilateral,Ne.symm hi,hi]
    · simp
  rw [sideWeight,ite_eq_left proper,h,max_eq_right (by linarith)]

/-- Proposition 3, overlap of positive sides for every t < 1. -/
theorem overlapping_sides_example (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t < 1) :
    sideWeight Finset.univ equilateral t ({0, 1} : Finset (Fin 3)) = (1 - t) / 2 ∧
    sideWeight Finset.univ equilateral t ({0, 2} : Finset (Fin 3)) = (1 - t) / 2 := by
  exact ⟨equilateral_side t ht0 ht1 1 2 (by decide) (by decide) (by decide) (by decide),
    equilateral_side t ht0 ht1 2 1 (by decide) (by decide) (by decide) (by decide)⟩

end SidedSplits
