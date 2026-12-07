import TreeCapacity.Defs

set_option autoImplicit false

open scoped BigOperators
open Finset

namespace TreeCapacity

private theorem pairs_four : subjectPairs 4 =
    ({{0,1}, {0,2}, {0,3}, {1,2}, {1,3}, {2,3}} : Finset (Rows 4)) := by decide

private theorem triples_four : (Finset.univ : Rows 4).powersetCard 3 =
    ({{0,1,2}, {0,1,3}, {0,2,3}, {1,2,3}} : Finset (Rows 4)) := by decide

/-- Incident capacity bounds every pair packing at the first-only prefix. -/
theorem starAnyPairPacking (weight : Rows 4 → ℝ)
    (_hWeight : ∀ S ∈ subjectPairs 4, 0 ≤ weight S)
    (hCap : ∀ i : Fin 4,
       (subjectPairs 4).sum (fun S => if i ∈ S then weight S else 0) ≤ 1) :
    (subjectPairs 4).sum (fun S => weight S * starPairCost S) ≤ 3 := by
  have c0 := hCap 0
  have c1 := hCap 1
  have c2 := hCap 2
  have c3 := hCap 3
  simp (disch := decide) [pairs_four, starPairCost, sum_insert] at c0 c1 c2 c3 ⊢
  linarith

/-- Uniform triple weights meet each leaf-edge capacity and improve the certificate. -/
theorem starUniformTriples :
    (∀ i : Fin 4, (Finset.powersetCard 3 (Finset.univ : Rows 4)).sum
      (fun S => if i ∈ S then (1 / 3 : ℝ) else 0) ≤ 1) ∧
    (Finset.powersetCard 3 (Finset.univ : Rows 4)).sum
      (fun S => (1 / 3 : ℝ) * starTripleCost S) = 11 / 3 := by
  constructor
  · intro i
    fin_cases i <;> simp (disch := decide) [triples_four, sum_insert] <;> norm_num
  · simp (disch := decide) [triples_four, starTripleCost, sum_insert]
    norm_num

/-- The binary four-leaf star cost cannot be encoded by fixed pair mismatch weights. -/
theorem binaryStarHasNoFixedPairWeights :
    ¬ ∃ weight : Rows 4 → ℝ, ∀ minority, mismatchCut weight minority = binaryStarCost minority := by
  rintro ⟨weight,h⟩
  have a := h {0}
  have b := h {1}
  have c := h {2}
  have d := h {3}
  have ab := h {0,1}
  have ac := h {0,2}
  have ad := h {0,3}
  simp (disch := decide) [mismatchCut, binaryStarCost, pairs_four, sum_insert, Finset.inter_insert,
    Finset.card_insert_of_notMem] at a b c d ab ac ad
  linarith

end TreeCapacity
