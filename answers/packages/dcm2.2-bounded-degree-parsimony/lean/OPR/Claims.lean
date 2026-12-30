module

public import OPR.Radius

@[expose] public section

namespace OPR

variable {α : Type}

/-- `lem:clause` Site penalties add over the list of clauses. -/
theorem exact_score (vars : List α) (cs : List (Clause α)) (ρ : α → Mode) :
    profileScore vars cs ρ = profileBase vars cs + unsatisfied vars cs ρ :=
  profile_score vars cs ρ

/-- `lem:ports` Distinct variables allow a single assignment to represent every local choice. -/
theorem refinement_coverage [DecidableEq α] (vars : List α) (hn : vars.Nodup)
    {t : BTree (Taxon α)} (h : Skeleton.Refines (skeleton vars) t) :
    ∃ ρ : α → Mode, BTree.Same t (tree vars ρ) :=
  all_refinements vars hn h

/-- `thm:budget` Each excess budget is feasible precisely at the corresponding Boolean threshold. -/
theorem full_reduction [DecidableEq α] (vars : List α) (hn : vars.Nodup)
    (cs : List (Clause α)) (budget : Nat) :
    (∃ a : α → Bool, booleanUnsatisfied vars cs a ≤ budget) ↔
      OPRFeasible vars cs (profileBase vars cs + budget) :=
  sat_to_OPR vars hn cs budget

/-- `lem:fitch` Independent ancestral assignments attain the sum of the site minima. -/
theorem ancestral_semantics (cs : List (Clause α)) (t : BTree (Taxon α)) :
    (∃ es : ProfileExtension cs t, es.cost = treeScore cs t) ∧
      (∀ es : ProfileExtension cs t, treeScore cs t ≤ es.cost) :=
  ⟨profile_attains cs t, fun es => profile_lower es⟩

/-- `lem:input` The tree has distinct labels and linear size, with a polynomial matrix. -/
theorem input_certificate (vars : List α) (hn : vars.Nodup) (cs : List (Clause α)) :
    (skeleton vars).leaves.Nodup ∧
    (skeleton vars).leaves.length = 4 * vars.length + 2 ∧
    (∀ d ∈ unrootedDegrees vars, d ≤ 4) ∧
    (unrootedDegrees vars).length = 7 * vars.length + 2 ∧
    ((outputMatrix vars cs).map List.length).sum = cs.length * (4 * vars.length + 2) :=
  ⟨skeleton_leaves_nodup vars hn, skeleton_leaf_length vars, maximum_degree_four vars,
    input_vertex_count vars, output_matrix_entries vars cs⟩

/-- `lem:clause` The sites are balanced and each literal costs two differences. -/
theorem sparse_balanced_data (vars : List α) (c : Clause α) :
    (∀ bit : Bool, (((skeleton vars).leaves.map (character c)).count bit) =
      2 * vars.length + 1) ∧
    characterDistance vars c = 2 * clauseSize vars c :=
  ⟨balanced_character vars c, character_distance_formula vars c⟩

/-- `lem:influence` The distance bound and the influence restriction hold for arbitrary binary data. -/
theorem local_influence (vars : List α) (χ : BinaryCharacter α) :
    2 * (activeVars vars χ).length ≤ siteDistance vars χ ∧
      (∀ ρ σ : α → Mode,
        (∀ v ∈ vars, active χ v = true → ρ v = σ v) →
        siteScore vars χ ρ = siteScore vars χ σ) :=
  ⟨active_distance_bound vars χ, fun ρ σ h => site_agree_active vars χ ρ σ h⟩

/-- `thm:unary` Unary sites have an exact separable score and decision rule. -/
theorem unary_decomposition [DecidableEq α] (vars : List α) (hn : vars.Nodup)
    (cs : List (BinaryCharacter α)) (h : ∀ χ ∈ cs, (activeVars vars χ).length ≤ 1)
    (ρ : α → Mode) (budget : Nat) :
    binaryProfileScore cs (tree vars ρ) = constantCost (compileProfile vars cs) +
      (vars.map (fun v => bucketCost (compileProfile vars cs) v (ρ v))).sum ∧
    (BinaryOPRFeasible vars cs budget ↔
      binaryProfileScore cs (tree vars (optimizeProfile vars cs)) ≤ budget) :=
  ⟨profile_decomposition vars hn cs h ρ, unary_refinement_decision vars hn cs h budget⟩

/-- `thm:unary` The coordinatewise algorithm is exact at radius three. -/
theorem radius_three_algorithm [DecidableEq α] (vars : List α) (hn : vars.Nodup)
    (cs : List (BinaryCharacter α)) (h : ∀ χ ∈ cs, siteDistance vars χ ≤ 3)
    (budget : Nat) :
    BinaryOPRFeasible vars cs budget ↔
      binaryProfileScore cs (tree vars (optimizeProfile vars cs)) ≤ budget :=
  radius_three_decision vars hn cs h budget

/-- `lem:fitch` Clause profiles have the same decision predicate as their binary matrix. -/
theorem clause_feasibility (vars : List α) (cs : List (Clause α)) (budget : Nat) :
    OPRFeasible vars cs budget ↔ BinaryOPRFeasible vars (cs.map character) budget := by
  simp only [OPRFeasible, BinaryOPRFeasible, binary_profile_budget_iff,
    profile_extension_budget_iff, binaryProfileScore, treeScore, List.map_map]
  rfl

end OPR
