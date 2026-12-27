module
public import SidedSplits.Fixed
public import SidedSplits.Tables
public import SidedSplits.Examples
public import SidedSplits.Continuity
import Mathlib.Tactic
@[expose] public noncomputable section
namespace SidedSplits
open Finset
open scoped Classical

variable {X : Type} [DecidableEq X] [Fintype X]

theorem symmetric_endpoint (D : Dissimilarity X) (hD : IsDissimilarity D) :
    reconstruction D 0 = bunemanReconstruction D ∧
    (reconstruction D 0 = D ↔ FourPoint D) := by
  constructor
  · funext x y
    by_cases h : x = y
    · subst y
      have zero (A : Finset X) : cut A x x = 0 := by simp [cut]
      simp [reconstruction,reconstructionUsing,bunemanReconstruction,zero]
    unfold reconstruction
    rw [reconstruction_cut _ _ _ _ h]
    simp only [bunemanReconstruction,zero_mul,zero_div,add_zero]
    apply sum_congr rfl
    intro A _
    by_cases p : ProperSide univ A
    · rw [sideWeight,ite_eq_left p,ite_eq_left p,(symmetric_score univ D hD A p).1]
    · simp [sideWeight,p]
  constructor
  · intro e
    rw [← e]
    exact (compatible_reconstruction D 0 le_rfl zero_le_one).fourPoint
  · intro hf
    apply fixed_of_dist hD
    intro x y
    exact distance_eq hD (fun A => (side_ok D 0 A).1) (side_fits D 0) x y
      (fourpoint_lower hD hf x y)

theorem extreme (D : Dissimilarity X) (w : Finset X → ℝ) (hw : ∀ A, 0 ≤ w A)
    (fit : Fits D 1 w) : Ultra (reconstructionUsing w 1) := by
  apply laminar_ultra w hw
  intro A C p q meet
  by_contra! h
  obtain ⟨x,hx⟩ := meet
  obtain ⟨hxA,hxC⟩ := mem_inter.mp hx
  obtain ⟨y,hyA,hyC⟩ := not_subset.mp h.1
  obtain ⟨z,hzC,hzA⟩ := not_subset.mp h.2
  have a := fit A p x hxA y hyA z hzA z hzA
  have c := fit C q x hxC z hzC y hyC y hyC
  unfold contrast at *
  linarith

theorem ultrametric_endpoint (D : Dissimilarity X) (hD : IsDissimilarity D) :
    IsDissimilarity (reconstruction D 1) ∧ Ultra (reconstruction D 1) ∧
    (reconstruction D 1 = D ↔ Ultra D) := by
  have sn := fun A => (side_ok D 1 A).1
  have u : Ultra (reconstruction D 1) := extreme D _ sn (side_fits D 1)
  refine ⟨(compatible_reconstruction D 1 zero_le_one le_rfl).isDissimilarity,u,?_,?_⟩
  · intro h
    rwa [h] at u
  · intro hu
    apply fixed_of_dist hD
    intro x y
    apply distance_eq hD sn (side_fits D 1)
    exact fun A p q r hr h => (ultra_lower hD hu x y A p q r hr h).1

theorem global_gap_endpoints (D : Dissimilarity X) (hD : IsDissimilarity D) :
    (∀ A : Finset X, ProperSide Finset.univ A →
      (0 < gapWeight Finset.univ D 1 A ↔ 0 < globalGap Finset.univ D A)) ∧
    (∀ t : ℝ, 0 ≤ t → t ≤ 1 → CompatibleSplitPseudometric (gapReconstruction D t)) ∧
    gapReconstruction D 0 = reconstruction D 0 ∧
    IsDissimilarity (gapReconstruction D 1) ∧ Ultra (gapReconstruction D 1) ∧
    (gapReconstruction D 1 = D ↔ Ultra D) := by
  have gn := fun A => (gap_ok D 1 A).1
  have gf := gap_fits D 1 zero_le_one le_rfl
  have u : Ultra (gapReconstruction D 1) := extreme D _ gn gf
  refine ⟨?_,gap_compatible D,?_,(gap_compatible D 1 zero_le_one le_rfl).isDissimilarity,
    u,?_,?_⟩
  · intro A p
    simp [gapWeight,p,lt_max_iff]
  · have eq : gapWeight univ D 0 = sideWeight univ D 0 := by
      funext A
      simp [gapWeight,sideWeight]
    rw [gapReconstruction,reconstruction,eq]
  · intro h
    rwa [h] at u
  · intro hu
    apply fixed_of_dist hD
    intro x y
    apply distance_eq hD gn gf
    exact fun A p q r hr h => (ultra_lower hD hu x y A p q r hr h).2

end SidedSplits
