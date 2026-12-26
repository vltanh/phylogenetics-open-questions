module
public import SidedSplits.Orientation
import Mathlib.Tactic

@[expose] public noncomputable section

namespace SidedSplits

open Finset
open scoped Classical

variable {X : Type} [DecidableEq X] [Fintype X]

/-- A positive gap in the projections along the path from x to y gives
the same lower bound for all contrasts across the split. -/
theorem fourpoint_lower {D : Dissimilarity X} (hD : IsDissimilarity D) (hf : FourPoint D)
    (x y : X) (A : Finset X) (hx : x ∈ A) (hy : y ∉ A) (r : ℝ) (hr : 0 < r)
    (h : ∀ b ∈ A, ∀ c ∉ A, r ≤ contrast D 0 x b c y) :
    r ≤ sideWeight univ D 0 A := by
  have hA : ProperSide univ A :=
    ⟨subset_univ _, ⟨x, hx⟩, ⟨y, mem_sdiff.mpr ⟨mem_univ _, hy⟩⟩⟩
  have gap (b : X) (hb : b ∈ A) (c : X) (hc : c ∉ A) :
      2 * r ≤ D x c + D b y - D x b - D c y := by
    have hg := h b hb c hc
    unfold contrast at hg
    linarith only [hg]
  have across (b : X) (hb : b ∈ A) (c : X) (hc : c ∉ A) :
      D x c + D b y ≤ D x y + D b c := by
    have hbc := hf x c b y
    rw [hD.2.2 c b] at hbc
    rcases le_max_iff.mp hbc with hle | hle
    · linarith only [hle, gap b hb c hc, hr]
    · exact hle
  have within (a b : X) :
      D a b + D x y ≤ D x a + D b y ∨ D a b + D x y ≤ D a y + D x b := by
    have hab := hf a b x y
    rw [hD.2.2 a x, hD.2.2 b x] at hab
    exact le_max_iff.mp hab
  rw [sideWeight, ite_eq_left hA]
  refine le_trans (le_score hA ?_) (le_max_right _ _)
  intro a ha b hb c hc d hd
  have hc' := (mem_sdiff.mp hc).2
  have hd' := (mem_sdiff.mp hd).2
  have hac := across a ha c hc'
  have hbd := across b hb d hd'
  unfold contrast
  rcases within a b with hab | hab <;> rcases within c d with hcd | hcd
  · linarith only [hac, hbd, hab, hcd, gap a ha d hd']
  · linarith only [hac, hbd, hab, hcd, gap a ha c hc']
  · linarith only [hac, hbd, hab, hcd, gap b hb d hd']
  · linarith only [hac, hbd, hab, hcd, gap b hb c hc']

/-- A gap between inner and outer radii at x bounds the global gap as well
as the one-sided contrast for an ultrametric. -/
theorem ultra_lower {D : Dissimilarity X} (hD : IsDissimilarity D) (hf : Ultra D)
    (x y : X) (A : Finset X) (hx : x ∈ A) (hy : y ∉ A) (r : ℝ) (hr : 0 < r)
    (h : ∀ b ∈ A, ∀ c ∉ A, r ≤ contrast D 1 x b c y) :
    r ≤ sideWeight univ D 1 A ∧ r ≤ gapWeight univ D 1 A := by
  have hA : ProperSide univ A :=
    ⟨subset_univ _, ⟨x, hx⟩, ⟨y, mem_sdiff.mpr ⟨mem_univ _, hy⟩⟩⟩
  have gap (b : X) (hb : b ∈ A) (c : X) (hc : c ∉ A) :
      r ≤ D x c - D x b := by
    simpa [contrast] using h b hb c hc
  have uniform : ∀ a ∈ A, ∀ b ∈ A, ∀ c ∈ univ \ A, ∀ d ∈ A, r ≤ D a c - D b d := by
    intro a ha b hb c hc d hd
    have hc' := (mem_sdiff.mp hc).2
    have hxc : D x c ≤ D a c := by
      have hca := hf x c a
      rw [hD.2.2 c a] at hca
      rcases le_max_iff.mp hca with hle | hle
      · linarith only [hle, gap a ha c hc', hr]
      · exact hle
    have hbd := hf b d x
    rw [hD.2.2 b x, hD.2.2 d x] at hbd
    rcases le_max_iff.mp hbd with hle | hle
    · linarith only [hxc, hle, gap b hb c hc']
    · linarith only [hxc, hle, gap d hd c hc']
  rw [sideWeight, gapWeight, ite_eq_left hA, ite_eq_left hA]
  constructor
  · refine le_trans (le_score hA ?_) (le_max_right _ _)
    intro a ha b hb c hc d hd
    simpa [contrast] using uniform a ha a ha c hc b hb
  · simpa using (le_gap hA uniform).trans (le_max_right (0 : ℝ) _)

end SidedSplits
