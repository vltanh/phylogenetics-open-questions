module

public import PLRDiameter.CutoffDefs
public import PLRDiameter.StructureDefs
public import PLRDiameter.PopulationCapacities
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Linarith

@[expose] public section

namespace PLRDiameter.Cutoff

open GeneTree

/-- Both reconciled input topologies are binary. -/
theorem binary : first.Binary ∧ second.Binary := by
  simp [first, second, GeneTree.Binary]

/-- Both witnesses are valid reconciliations of the same two-species population. -/
theorem inputs : InSpace species multiplicity first ∧
    InSpace species multiplicity second ∧
    first.Matching second toSecond ∧ second.Matching first toFirst := by
  simp [InSpace, Admissible, Reconciled, SpeciesShape.leafSet,
    SpeciesShape.leaves, SpeciesShape.genes, SpeciesShape.assignment,
    species, multiplicity, first, second, leaves, separates, GeneTree.species,
    Matching, IsLCA, nodes, toSecond, toFirst]
  decide +kernel

/-- The exact symmetric path and label components are one and three. -/
theorem components : totalPath SpeciesShape.assignment first second toSecond toFirst = 1 ∧
    totalLabel first second toSecond toFirst = 3 := by
  norm_num [totalPath, totalLabel, directedPath, directedLabel, internals,
    first, second, toSecond, toFirst, GeneTree.species, label,
    SpeciesShape.assignment, pathDistance, commonPrefix]

theorem capacities : J species.leafSet SpeciesShape.assignment (species.genes [] multiplicity) = 1 ∧
    species.occupied [] multiplicity = 2 := by
  rw [SpeciesShape.J_genes_eq_belowCapacity]
  norm_num [species, SpeciesShape.belowCapacity, SpeciesShape.total,
    SpeciesShape.genes, SpeciesShape.occupied, multiplicity]

/-- The independent-weight condition is sharp: the same pair defeats the
formula whenever the label coefficient is strictly greater than the path coefficient. -/
theorem below_weight_regime (a b : ℝ) (hab : a < b) :
    diameterValue species multiplicity a b <
      plrCost a b SpeciesShape.assignment first second toSecond toFirst := by
  simp only [diameterValue, plrCost, components.1, components.2,
    capacities.1, capacities.2]
  norm_num
  linarith

theorem not_diameter_below_weight_regime (a b : ℝ) (hab : a < b) :
    ¬ IsDiameter species multiplicity a b (diameterValue species multiplicity a b) := by
  intro hd
  exact (not_le_of_gt (below_weight_regime a b hab))
    (hd.1 first second toSecond toFirst inputs.1 inputs.2.1 inputs.2.2.1 inputs.2.2.2)

/-- The path-dominant diameter formula is strictly too small below one half. -/
theorem below_half (α : ℝ) (hα : α < 1 / 2) :
    diameterValue species multiplicity α (1 - α) <
      plrCost α (1 - α) SpeciesShape.assignment first second toSecond toFirst := by
  simp only [diameterValue, plrCost, components.1, components.2,
    capacities.1, capacities.2]
  norm_num
  linarith

theorem not_diameter_below_half (α : ℝ) (hα : α < 1 / 2) :
    ¬ IsDiameter species multiplicity α (1 - α)
      (diameterValue species multiplicity α (1 - α)) := by
  intro hd
  exact (not_le_of_gt (below_half α hα))
    (hd.1 first second toSecond toFirst inputs.1 inputs.2.1 inputs.2.2.1 inputs.2.2.2)

end PLRDiameter.Cutoff
