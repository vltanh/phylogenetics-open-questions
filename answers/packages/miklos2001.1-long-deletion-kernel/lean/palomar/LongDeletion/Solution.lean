import LongDeletion.Defs

open scoped BigOperators
open Filter LongDeletion

namespace LongDeletionChallenge

/-- Equation (5), with a Poisson tail for truncating the matrix series. -/
theorem uniformizationTail {α : Type*} [Fintype α] [DecidableEq α]
    (rates : Rates) (terminal : Bool) (marker : α) (K J : ℕ) (t : ℝ)
    (ht : 0 ≤ t) (x y : List α) :
    let partial := ∑ j ∈ Finset.range (J + 1), finiteTerm rates terminal marker K t x y j
    let visit := finiteKernel rates terminal marker K t x y
    partial ≤ visit ∧
      visit - partial ≤ 1 - ∑ j ∈ Finset.range (J + 1), poissonWeight (t * leaveRate rates K) j := by
  sorry

/-- Equation (3), omitting the separately independent letter factor. -/
theorem factorHomology (rates : Rates) (n : ℕ) (t : ℝ) (ht : 0 ≤ t)
    (word : Marks n) (hword : ordered word) :
    Tendsto (fun K => factoredFinite rates n K t word) atTop
      (nhds (fullKernel rates n t word)) := by
  sorry

/-- Theorem 2, mass of paths that have never left the finite word set. -/
theorem globalCutoff (rates : Rates) (n K : ℕ) (hn : n ≤ K)
    (t h : ℝ) (ht : 0 ≤ t) (hlo : 1 < h) (hhi : h < 1 / (1 - rates.stop)) :
    0 ≤ crossMass rates n K t ∧ crossMass rates n K t ≤ exitBound rates n K t h := by
  sorry

/-- Theorem 2, the normalized full transition law at every finite time. -/
theorem nonexplosion (rates : Rates) (n : ℕ) (t : ℝ) (ht : 0 ≤ t) :
    HasSum (fullKernel rates n t) 1 := by
  sorry

/-- Theorem 2, common error bound for the specified homology. -/
theorem homologyCutoff (rates : Rates) (n K : ℕ) (hn : n ≤ K)
    (t h : ℝ) (ht : 0 ≤ t) (hlo : 1 < h) (hhi : h < 1 / (1 - rates.stop))
    (word : Marks n) (hword : ordered word) :
    0 ≤ fullKernel rates n t word - factoredFinite rates n K t word ∧
      fullKernel rates n t word - factoredFinite rates n K t word ≤ exitBound rates n K t h := by
  sorry

/-- Theorem 2, the same common error bound for the raw observed word. -/
theorem rawCutoff {α : Type*} [Fintype α] [DecidableEq α] (rates : Rates) (law : ResidueLaw α)
    (n K : ℕ) (hn : n ≤ K) (t h : ℝ) (ht : 0 ≤ t) (hlo : 1 < h)
    (hhi : h < 1 / (1 - rates.stop)) (parent : Fin n → α) (observed : List α) :
    0 ≤ rawLikelihood rates law t parent observed - rawFinite rates law K t parent observed ∧
      rawLikelihood rates law t parent observed - rawFinite rates law K t parent observed ≤
        exitBound rates n K t h := by
  sorry

end LongDeletionChallenge
