module

public import BinaryPLR.Witnesses
public import BinaryPLR.Weights

@[expose] public section

namespace BinaryPLR

variable {R : Type*} [AddCommMonoid R]

theorem label_costs (u v : R) :
    weighted u v labelMap labelA labelB = 0 ∧
    weighted u v labelMap labelB labelC = v + v + v ∧
    weighted u v labelMap labelA labelC = v + v + v + v := by
  have h := label_component_costs
  have h0 : totalPath labelMap labelA labelB = 0 := congrArg Prod.fst h.1
  have h1 : totalLabel labelA labelB = 0 := congrArg Prod.snd h.1
  have h2 : totalPath labelMap labelB labelC = 0 := congrArg Prod.fst h.2.1
  have h3 : totalLabel labelB labelC = 3 := congrArg Prod.snd h.2.1
  have h4 : totalPath labelMap labelA labelC = 0 := congrArg Prod.fst h.2.2
  have h5 : totalLabel labelA labelC = 4 := congrArg Prod.snd h.2.2
  simp only [weighted, h0, h1, h2, h3, h4, h5, repeatAdd, zero_add, and_self]

theorem path_costs (u v : R) :
    weighted u v pathMap pathA pathB = 0 ∧
    weighted u v pathMap pathB pathC = u ∧
    weighted u v pathMap pathA pathC = u + u := by
  have h := path_component_costs
  have h0 : totalPath pathMap pathA pathB = 0 := congrArg Prod.fst h.1
  have h1 : totalLabel pathA pathB = 0 := congrArg Prod.snd h.1
  have h2 : totalPath pathMap pathB pathC = 1 := congrArg Prod.fst h.2.1
  have h3 : totalLabel pathB pathC = 0 := congrArg Prod.snd h.2.1
  have h4 : totalPath pathMap pathA pathC = 2 := congrArg Prod.fst h.2.2
  have h5 : totalLabel pathA pathC = 0 := congrArg Prod.snd h.2.2
  simp only [weighted, h0, h1, h2, h3, h4, h5, repeatAdd, zero_add, add_zero, and_self]

theorem positive_label_costs (u v : R) :
    weighted u v labelMap labelA positiveLabelB = v + v ∧
    weighted u v labelMap positiveLabelB labelC = v ∧
    weighted u v labelMap labelA labelC = v + v + v + v := by
  have h := positive_label_component_costs
  have h0 : totalPath labelMap labelA positiveLabelB = 0 := congrArg Prod.fst h.1
  have h1 : totalLabel labelA positiveLabelB = 2 := congrArg Prod.snd h.1
  have h2 : totalPath labelMap positiveLabelB labelC = 0 := congrArg Prod.fst h.2.1
  have h3 : totalLabel positiveLabelB labelC = 1 := congrArg Prod.snd h.2.1
  have h4 : totalPath labelMap labelA labelC = 0 := congrArg Prod.fst h.2.2
  have h5 : totalLabel labelA labelC = 4 := congrArg Prod.snd h.2.2
  simp only [weighted, h0, h1, h2, h3, h4, h5, repeatAdd, zero_add, and_self]

theorem positive_path_costs (u v : R) :
    weighted u v pathMap positivePathA positivePathB = u ∧
    weighted u v pathMap positivePathB positivePathC = u ∧
    weighted u v pathMap positivePathA positivePathC = u + u + u := by
  have h := positive_path_component_costs
  have h0 : totalPath pathMap positivePathA positivePathB = 1 := congrArg Prod.fst h.1
  have h1 : totalLabel positivePathA positivePathB = 0 := congrArg Prod.snd h.1
  have h2 : totalPath pathMap positivePathB positivePathC = 1 := congrArg Prod.fst h.2.1
  have h3 : totalLabel positivePathB positivePathC = 0 := congrArg Prod.snd h.2.1
  have h4 : totalPath pathMap positivePathA positivePathC = 3 := congrArg Prod.fst h.2.2
  have h5 : totalLabel positivePathA positivePathC = 0 := congrArg Prod.snd h.2.2
  simp only [weighted, h0, h1, h2, h3, h4, h5, repeatAdd, zero_add, add_zero, and_self]

theorem uniform_weighted_costs (u v : R) :
    weighted u v uniformMap uniformA uniformB = u + (v + v) ∧
    weighted u v uniformMap uniformB uniformC = u + v ∧
    weighted u v uniformMap uniformA uniformC = (u + u + u) + (v + v + v + v) := by
  have h := uniform_component_costs
  have h0 : totalPath uniformMap uniformA uniformB = 1 := congrArg Prod.fst h.1
  have h1 : totalLabel uniformA uniformB = 2 := congrArg Prod.snd h.1
  have h2 : totalPath uniformMap uniformB uniformC = 1 := congrArg Prod.fst h.2.1
  have h3 : totalLabel uniformB uniformC = 1 := congrArg Prod.snd h.2.1
  have h4 : totalPath uniformMap uniformA uniformC = 3 := congrArg Prod.fst h.2.2
  have h5 : totalLabel uniformA uniformC = 4 := congrArg Prod.snd h.2.2
  simp only [weighted, h0, h1, h2, h3, h4, h5, repeatAdd, zero_add, and_self]

theorem uniform_weighted_margin (u v : R) :
    weighted u v uniformMap uniformA uniformC =
      weighted u v uniformMap uniformA uniformB +
      weighted u v uniformMap uniformB uniformC + (u + v) := by
  obtain ⟨h0, h1, h2⟩ := uniform_weighted_costs u v
  rw [h0, h1, h2]
  ac_rfl

theorem compact_weighted_costs (u v : R) :
    weighted u v pathMap compactA compactB = u ∧
    weighted u v pathMap compactB compactC = u + (v + v) ∧
    weighted u v pathMap compactA compactC = (u + u + u) + (v + v + v) := by
  have h := compact_component_costs
  have h0 : totalPath pathMap compactA compactB = 1 := congrArg Prod.fst h.1
  have h1 : totalLabel compactA compactB = 0 := congrArg Prod.snd h.1
  have h2 : totalPath pathMap compactB compactC = 1 := congrArg Prod.fst h.2.1
  have h3 : totalLabel compactB compactC = 2 := congrArg Prod.snd h.2.1
  have h4 : totalPath pathMap compactA compactC = 3 := congrArg Prod.fst h.2.2
  have h5 : totalLabel compactA compactC = 3 := congrArg Prod.snd h.2.2
  simp only [weighted, h0, h1, h2, h3, h4, h5, repeatAdd, zero_add, add_zero, and_self]

theorem compact_weighted_margin (u v : R) :
    weighted u v pathMap compactA compactC =
      weighted u v pathMap compactA compactB +
      weighted u v pathMap compactB compactC + (u + v) := by
  obtain ⟨h0, h1, h2⟩ := compact_weighted_costs u v
  rw [h0, h1, h2]
  ac_rfl

section Order

variable [PartialOrder R] [AddLeftMono R] [AddLeftStrictMono R]

theorem compact_weighted_failure (u v : R) (h : 0 < u + v) :
    AdmissibleTriple pathSpecies pathMap compactA compactB compactC ∧
    (leafList compactA).length = 5 ∧ pathSpecies.length = 3 ∧
    weighted u v pathMap compactA compactB + weighted u v pathMap compactB compactC <
      weighted u v pathMap compactA compactC := by
  refine ⟨compact_admissible, compact_size.1, compact_size.2, ?_⟩
  rw [compact_weighted_margin]
  exact lt_add_of_pos_right _ h

/-- In fact only positivity of the sum of the weights is needed for strict failure. -/
theorem uniform_weighted_violation (u v : R) (h : 0 < u + v) :
    weighted u v uniformMap uniformA uniformB +
      weighted u v uniformMap uniformB uniformC <
      weighted u v uniformMap uniformA uniformC := by
  rw [uniform_weighted_margin]
  exact lt_add_of_pos_right _ h

theorem uniform_positive_weighted_failure (u v : R)
    (hu : 0 ≤ u) (hv : 0 ≤ v) (huv : 0 < u + v) :
    0 < weighted u v uniformMap uniformA uniformB ∧
    0 < weighted u v uniformMap uniformB uniformC ∧
    0 < weighted u v uniformMap uniformA uniformC ∧
    weighted u v uniformMap uniformA uniformA = 0 ∧
    weighted u v uniformMap uniformA uniformB +
      weighted u v uniformMap uniformB uniformC <
      weighted u v uniformMap uniformA uniformC := by
  obtain ⟨h0, h1, h2⟩ := uniform_weighted_costs u v
  have hab : 0 < weighted u v uniformMap uniformA uniformB := by
    rw [h0, ← add_assoc]
    exact lt_of_lt_of_le huv (le_add_of_nonneg_right hv)
  have hbc : 0 < weighted u v uniformMap uniformB uniformC := by rwa [h1]
  have htri := uniform_weighted_violation u v huv
  have hac : 0 < weighted u v uniformMap uniformA uniformC :=
    lt_trans (add_pos hab hbc) htri
  refine ⟨hab, hbc, hac, ?_, htri⟩
  have hp : totalPath uniformMap uniformA uniformA = 0 := by decide +kernel
  have hl : totalLabel uniformA uniformA = 0 := by decide +kernel
  simp only [weighted, hp, hl, repeatAdd, zero_add]

/-- One fixed, fully certified nine-gene/five-species triple defeats every
nonzero nonnegative weighting of the two PLR components. -/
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
  obtain ⟨hab, hbc, hac, _, htri⟩ := uniform_positive_weighted_failure u v hu hv huv
  exact ⟨uniform_admissible, uniform_size.1, uniform_size.2, hab, hbc, hac, htri⟩

theorem label_violation (u v : R) (hv : 0 < v) :
    weighted u v labelMap labelA labelB = 0 ∧
    weighted u v labelMap labelB labelC < weighted u v labelMap labelA labelC := by
  obtain ⟨h0, h1, h2⟩ := label_costs u v
  refine ⟨h0, ?_⟩
  rw [h1, h2]
  exact lt_add_of_pos_right _ hv

theorem path_violation (u v : R) (hu : 0 < u) :
    weighted u v pathMap pathA pathB = 0 ∧
    weighted u v pathMap pathB pathC < weighted u v pathMap pathA pathC := by
  obtain ⟨h0, h1, h2⟩ := path_costs u v
  refine ⟨h0, ?_⟩
  rw [h1, h2]
  exact lt_add_of_pos_right _ hu

/-- No map into a space satisfying the triangle inequality can preserve
all three distances of the fixed witness. -/
theorem no_distance_preserving_quotient (u v : R) (h : 0 < u + v)
    (X : Type*) (d : X → X → R) (htri : ∀ x y z, d x z ≤ d x y + d y z)
    (f : Tree → X)
    (hab : d (f uniformA) (f uniformB) = weighted u v uniformMap uniformA uniformB)
    (hbc : d (f uniformB) (f uniformC) = weighted u v uniformMap uniformB uniformC)
    (hac : d (f uniformA) (f uniformC) = weighted u v uniformMap uniformA uniformC) : False := by
  have h' := htri (f uniformA) (f uniformB) (f uniformC)
  rw [hab, hbc, hac] at h'
  exact (not_le_of_gt (uniform_weighted_violation u v h)) h'

end Order
end BinaryPLR
