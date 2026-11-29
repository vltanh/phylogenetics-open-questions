module

public import BinaryPLR.Main
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Ring

@[expose] public section

namespace BinaryPLR

theorem repeatAdd_real (n : Nat) (x : ℝ) : repeatAdd n x = (n : ℝ) * x := by
  induction n with
  | zero => simp [repeatAdd]
  | succ n ih =>
      simp only [repeatAdd, ih, Nat.cast_add, Nat.cast_one]
      ring

theorem weighted_real (u v : ℝ) (σ : Nat → Path) (a b : Tree) :
    weighted u v σ a b = u * (totalPath σ a b : ℝ) + v * (totalLabel a b : ℝ) := by
  simp only [weighted, repeatAdd_real]
  ring

/-- The original PLR dissimilarity. -/
def plr (α : ℝ) (σ : Nat → Path) (a b : Tree) : ℝ := weighted α (1 - α) σ a b

theorem compact_plr_costs (α : ℝ) :
    plr α pathMap compactA compactB = α ∧
    plr α pathMap compactB compactC = 2 - α ∧
    plr α pathMap compactA compactC = 3 := by
  obtain ⟨h0, h1, h2⟩ := compact_weighted_costs α (1 - α)
  unfold plr
  rw [h0, h1, h2]
  constructor
  · rfl
  constructor <;> ring

theorem compact_plr_positive (α : ℝ) (hlo : 0 < α) (hhi : α ≤ 1) :
    0 < plr α pathMap compactA compactB ∧
    0 < plr α pathMap compactB compactC ∧
    0 < plr α pathMap compactA compactC := by
  obtain ⟨h0, h1, h2⟩ := compact_plr_costs α
  rw [h0, h1, h2]
  refine ⟨hlo, sub_pos.mpr (lt_of_le_of_lt hhi one_lt_two), ?_⟩
  norm_num

theorem compact_binary_plr_failure (α : ℝ) :
    AdmissibleTriple pathSpecies pathMap compactA compactB compactC ∧
    (leafList compactA).length = 5 ∧ pathSpecies.length = 3 ∧
    plr α pathMap compactA compactC =
      plr α pathMap compactA compactB + plr α pathMap compactB compactC + 1 := by
  refine ⟨compact_admissible, compact_size.1, compact_size.2, ?_⟩
  obtain ⟨h0, h1, h2⟩ := compact_plr_costs α
  rw [h0, h1, h2]
  ring

theorem uniform_plr_costs (α : ℝ) :
    plr α uniformMap uniformA uniformB = 2 - α ∧
    plr α uniformMap uniformB uniformC = 1 ∧
    plr α uniformMap uniformA uniformC = 4 - α := by
  obtain ⟨h0, h1, h2⟩ := uniform_weighted_costs α (1 - α)
  unfold plr
  rw [h0, h1, h2]
  constructor
  · ring
  constructor <;> ring

theorem fixed_binary_plr_failure (α : ℝ) (hlo : 0 ≤ α) (hhi : α ≤ 1) :
    AdmissibleTriple uniformSpecies uniformMap uniformA uniformB uniformC ∧
    (leafList uniformA).length = 9 ∧ uniformSpecies.length = 5 ∧
    0 < plr α uniformMap uniformA uniformB ∧
    0 < plr α uniformMap uniformB uniformC ∧
    0 < plr α uniformMap uniformA uniformC ∧
    plr α uniformMap uniformA uniformC =
      plr α uniformMap uniformA uniformB + plr α uniformMap uniformB uniformC + 1 := by
  have hv : 0 ≤ 1 - α := sub_nonneg.mpr hhi
  have hs : α + (1 - α) = 1 := by ring
  have hp : 0 < α + (1 - α) := by rw [hs]; exact zero_lt_one
  obtain ⟨hadm, hsize, hspecies, hab, hbc, hac, _⟩ :=
    fixed_binary_triangle_failure α (1 - α) hlo hv hp
  refine ⟨hadm, hsize, hspecies, hab, hbc, hac, ?_⟩
  unfold plr
  rw [uniform_weighted_margin, hs]

end BinaryPLR
