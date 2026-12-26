module

public import EssentialMedian.Gap

import Mathlib.Tactic.Linarith

@[expose] public section

/-! Distance-level perturbations stay in the original ultrametric cone. -/
namespace EssentialMedian
variable {E I : Type*} [Fintype E] [Nonempty E] [Fintype I] [DecidableEq I]

lemma lower_level_strict {height : I → ℝ} {ε : ℝ} (hε : 0 ≤ ε)
    (hgap : ∀ j k, height j < height k → ε < height k - height j)
    (i j k : I) (hjk : height j < height k) :
    height j - (if j = i then ε else 0) < height k - (if k = i then ε else 0) := by
  have hg := hgap j k hjk
  by_cases hj : j = i
  · subst j
    by_cases hk : k = i
    · subst k
      exact False.elim ((lt_irrefl _) hjk)
    · simp only [ite_true, if_neg hk]
      linarith
  · by_cases hk : k = i
    · subst k
      simp only [if_neg hj, ite_true]
      linarith
    · simp only [if_neg hj, if_neg hk, sub_zero]
      exact hjk

/-- Lowering one distance level by less than every gap preserves every comparison. -/
theorem block_same_order (u : E → ℝ) (label : E → I) (height : I → ℝ)
    (hheight : Function.Injective height) (hlevel : ∀ e, u e = height (label e))
    {ε : ℝ} (hε : 0 ≤ ε)
    (hgap : ∀ j k, height j < height k → ε < height k - height j) (i : I) :
    SameDistanceOrder u (blockSample u label ε i) := by
  intro e f
  by_cases hef : label e = label f
  · simp only [blockSample, hlevel, hef, le_refl]
  · have hne : height (label e) ≠ height (label f) := hheight.ne hef
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hl := lower_level_strict hε hgap i (label e) (label f) hlt
      rw [hlevel e, hlevel f]
      constructor
      · intro _
        simpa only [blockSample, hlevel] using hl.le
      · intro _
        exact hlt.le
    · have hl := lower_level_strict hε hgap i (label f) (label e) hgt
      rw [hlevel e, hlevel f]
      constructor
      · intro h
        exact False.elim (not_le_of_gt hgt h)
      · intro h
        have he : ¬ blockSample u label ε i e ≤ blockSample u label ε i f := by
          simpa only [blockSample, hlevel] using not_le_of_gt hl
        exact False.elim (he h)

/-- An intrinsic ultrametric bridge: positivity, symmetry and the strong triangle inequality
are proved for each sample, rather than assumed as unverified geometric properties. -/
theorem block_is_ultrametric {α : Type*} [Fintype α] [DecidableEq α]
    [Nonempty (TaxonPair α)] (u : TaxonPair α → ℝ) (hu : IsUltrametric u)
    (label : TaxonPair α → I) (height : I → ℝ) (hheight : Function.Injective height)
    (hlevel : ∀ e, u e = height (label e)) {ε : ℝ} (hε : 0 ≤ ε)
    (hsmall : ∀ e, ε < u e)
    (hgap : ∀ j k, height j < height k → ε < height k - height j) (i : I) :
    IsUltrametric (blockSample u label ε i) := by
  have ho := block_same_order u label height hheight hlevel hε hgap i
  rcases hu with ⟨hpos, hsymm, htri⟩
  refine ⟨?_, ?_, ?_⟩
  · intro a b h
    have hs := hsmall ⟨(a,b), h⟩
    by_cases hi : label ⟨(a,b),h⟩ = i
    · simp only [blockSample, if_pos hi]
      linarith
    · simp only [blockSample, if_neg hi, sub_zero]
      exact hpos a b h
  · intro a b h
    have he := hsymm a b h
    have hl : label ⟨(a,b),h⟩ = label ⟨(b,a),Ne.symm h⟩ := by
      apply hheight
      simpa only [← hlevel] using he
    simp only [blockSample, he, hl]
  · intro a b c hab hac hbc
    rcases le_max_iff.mp (htri a b c hab hac hbc) with hl | hr
    · exact le_trans ((ho _ _).mp hl) (le_max_left _ _)
    · exact le_trans ((ho _ _).mp hr) (le_max_right _ _)

end EssentialMedian
