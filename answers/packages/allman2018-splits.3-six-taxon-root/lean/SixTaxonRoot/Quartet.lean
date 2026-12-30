module

public import SixTaxonRoot.QuartetDefs
public import Mathlib.Tactic.FinCases
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

@[expose] public section
namespace SixTaxonRoot

theorem quartet_ambiguity (u v b : ℝ)
    (hu : 0 < u) (hu1 : u < 1) (hv : 0 < v) (hv1 : v < 1) :
    0 < u * v ∧ u * v < 1 ∧ quartetFork u v = quartetChain (u * v) b ∧
    ∀ i, quartetFork u v i = (if i = 0 then 1 - u * v else 0) + u * v / 3 := by
  have first (i : Fin 3) : firstPair [1, 2, 4] i = 1 / 3 ∧
      firstPair [1, 2, 4, 8] i = 1 / 3 := by
    fin_cases i <;>
      norm_num [firstPair, merges, quartetMask, pairCount, List.zipIdx]
  refine ⟨mul_pos hu hv, (mul_lt_of_lt_one_right hu hv1).trans hu1, ?_, ?_⟩
  · funext i
    rw [quartetFork, quartetChain, (first i).1, (first i).2]
    ring
  · intro i
    rw [quartetFork, (first i).2]
    split <;> ring

end SixTaxonRoot
