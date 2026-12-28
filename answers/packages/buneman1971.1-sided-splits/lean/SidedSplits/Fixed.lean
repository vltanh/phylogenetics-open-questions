module
public import SidedSplits.Triple
public import SidedSplits.Projection
public import SidedSplits.Tree
public import SidedSplits.Laminar
public import SidedSplits.Flat
import Mathlib.Tactic
@[expose] public noncomputable section
namespace SidedSplits
open Finset
open scoped Classical

variable {X : Type} [DecidableEq X] [Fintype X]

theorem side_ok (D : Dissimilarity X) (t : ℝ) (A : Finset X) :
    0 ≤ sideWeight univ D t A ∧ (0 < sideWeight univ D t A → ProperSide univ A) := by
  by_cases h : ProperSide univ A <;> simp [sideWeight,h]

theorem gap_ok (D : Dissimilarity X) (t : ℝ) (A : Finset X) :
    0 ≤ gapWeight univ D t A ∧ (0 < gapWeight univ D t A → ProperSide univ A) := by
  by_cases h : ProperSide univ A <;> simp [gapWeight,h]

theorem side_fits (D : Dissimilarity X) (t : ℝ) :
    Fits D t (sideWeight univ D t) := by
  intro A p a ha b hb c hc d hd
  have h := (side_ok D t A).2 p
  rw [sideWeight,ite_eq_left h] at p ⊢
  have pos : 0 < score univ D t A := (lt_max_iff.mp p).resolve_left (lt_irrefl _)
  rw [max_eq_right pos.le]
  exact score_le ha hb (mem_sdiff.mpr ⟨mem_univ _,hc⟩) (mem_sdiff.mpr ⟨mem_univ _,hd⟩)

theorem gap_fits (D : Dissimilarity X) (t : ℝ) (lo : 0 ≤ t) (hi : t ≤ 1) :
    Fits D t (gapWeight univ D t) := by
  intro A p a ha b hb c hc d hd
  have ub := gapWeight_univ_le (D := D) lo hi ha hb (mem_sdiff.mpr ⟨mem_univ _,hc⟩)
    (mem_sdiff.mpr ⟨mem_univ _,hd⟩)
  exact (le_max_iff.mp ub).resolve_left p.not_ge

theorem intermediate (D : Dissimilarity X) (hD : IsDissimilarity D) (t : ℝ)
    (ht : 0 < t) (lt : t < 1) :
    (reconstruction D t = D ↔ Ultra D ∧ Flat D) ∧
    (gapReconstruction D t = D ↔ Ultra D ∧ Flat D) := by
  have sn := fun A => (side_ok D t A).1
  have gn := fun A => (gap_ok D t A).1
  have gf := gap_fits D t ht.le lt.le
  constructor
  · refine ⟨rigid hD sn (side_fits D t) ht lt,fun ⟨hu,hf⟩ => ?_⟩
    apply fixed_of_dist hD
    intro x y
    apply distance_eq hD sn (side_fits D t)
    exact fun A p q r hr h => (flat_lower hD hu hf t ht.le lt.le x y A p q r hr h).1
  · refine ⟨rigid hD gn gf ht lt,fun ⟨hu,hf⟩ => ?_⟩
    apply fixed_of_dist hD
    intro x y
    apply distance_eq hD gn gf
    exact fun A p q r hr h => (flat_lower hD hu hf t ht.le lt.le x y A p q r hr h).2

theorem compatible_reconstruction (D : Dissimilarity X) (t : ℝ)
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    CompatibleSplitPseudometric (reconstruction D t) := by
  exact compatible_reconstructionUsing _ (side_ok D t) (positive_compatible univ D t) t ht0 ht1

theorem gap_compatible (D : Dissimilarity X) (t : ℝ) (lo : 0 ≤ t) (hi : t ≤ 1) :
    CompatibleSplitPseudometric (gapReconstruction D t) := by
  exact compatible_reconstructionUsing _ (gap_ok D t) (global_gap_compatibility univ D t lo hi)
    t lo hi

end SidedSplits
