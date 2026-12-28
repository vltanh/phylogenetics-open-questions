module

public import BinaryPLR.RealDefs

@[expose] public section

-- Shared imports contain definitions only; proof modules are not imported.


namespace BinaryPLRChallenge

open BinaryPLR
variable {R : Type*} [AddCommMonoid R]

theorem uniform_weighted_margin (u v : R) :
    weighted u v uniformMap uniformA uniformC =
      weighted u v uniformMap uniformA uniformB +
      weighted u v uniformMap uniformB uniformC + (u + v) := by
  sorry

section Order
variable [PartialOrder R] [AddLeftMono R] [AddLeftStrictMono R]

theorem fixed_binary_triangle_failure (u v : R)
    (hu : 0 ≤ u) (hv : 0 ≤ v) (huv : 0 < u + v) :
    AdmissibleTriple uniformSpecies uniformMap uniformA uniformB uniformC ∧
    (leafList uniformA).length = 9 ∧ uniformSpecies.length = 5 ∧
    0 < weighted u v uniformMap uniformA uniformB ∧
    0 < weighted u v uniformMap uniformB uniformC ∧
    0 < weighted u v uniformMap uniformA uniformC ∧
    weighted u v uniformMap uniformA uniformB +
      weighted u v uniformMap uniformB uniformC <
      weighted u v uniformMap uniformA uniformC := by
  sorry

theorem label_zero_distance_obstruction (u v : R) (hv : 0 < v) :
    AdmissibleTriple labelSpecies labelMap labelA labelB labelC ∧
    weighted u v labelMap labelA labelB = 0 ∧
    weighted u v labelMap labelB labelC < weighted u v labelMap labelA labelC := by
  sorry

theorem path_zero_distance_obstruction (u v : R) (hu : 0 < u) :
    AdmissibleTriple pathSpecies pathMap pathA pathB pathC ∧
    weighted u v pathMap pathA pathB = 0 ∧
    weighted u v pathMap pathB pathC < weighted u v pathMap pathA pathC := by
  sorry

theorem no_distance_preserving_quotient (u v : R) (h : 0 < u + v)
    (X : Type*) (d : X → X → R) (htri : ∀ x y z, d x z ≤ d x y + d y z)
    (f : Tree → X)
    (hab : d (f uniformA) (f uniformB) = weighted u v uniformMap uniformA uniformB)
    (hbc : d (f uniformB) (f uniformC) = weighted u v uniformMap uniformB uniformC)
    (hac : d (f uniformA) (f uniformC) = weighted u v uniformMap uniformA uniformC) : False := by
  sorry

end Order

/-- One fixed five-gene, three-species triple for every original PLR weight. -/
theorem compact_binary_plr_failure (α : ℝ) :
    AdmissibleTriple pathSpecies pathMap compactA compactB compactC ∧
    (leafList compactA).length = 5 ∧ pathSpecies.length = 3 ∧
    plr α pathMap compactA compactC =
      plr α pathMap compactA compactB + plr α pathMap compactB compactC + 1 := by
  sorry

theorem compact_plr_positive (α : ℝ) (hlo : 0 < α) (hhi : α ≤ 1) :
    0 < plr α pathMap compactA compactB ∧
    0 < plr α pathMap compactB compactC ∧
    0 < plr α pathMap compactA compactC := by
  sorry

/-- A fixed triple with all pairwise distances positive for every allowed weight. -/
theorem fixed_binary_plr_failure (α : ℝ) (hlo : 0 ≤ α) (hhi : α ≤ 1) :
    AdmissibleTriple uniformSpecies uniformMap uniformA uniformB uniformC ∧
    (leafList uniformA).length = 9 ∧ uniformSpecies.length = 5 ∧
    0 < plr α uniformMap uniformA uniformB ∧
    0 < plr α uniformMap uniformB uniformC ∧
    0 < plr α uniformMap uniformA uniformC ∧
    plr α uniformMap uniformA uniformC =
      plr α uniformMap uniformA uniformB + plr α uniformMap uniformB uniformC + 1 := by
  sorry

end BinaryPLRChallenge
