import OPR.Main
import OPR.Sparsity
import OPR.Radius

namespace OPRChallenge
open OPR

theorem exact_score (vars : List α) (cs : List (Clause α)) (ρ : α → Mode) :
    profileScore vars cs ρ = profileBase vars cs + unsatisfied vars cs ρ :=
  profile_score vars cs ρ

theorem refinement_coverage [DecidableEq α] (vars : List α) (hn : vars.Nodup)
    {t : BTree (Taxon α)} (h : Skeleton.Refines (skeleton vars) t) :
    ∃ ρ : α → Mode, BTree.Same t (tree vars ρ) :=
  all_refinements vars hn h

theorem full_reduction [DecidableEq α] (vars : List α) (hn : vars.Nodup)
    (cs : List (Clause α)) (budget : Nat) :
    (∃ a : α → Bool, booleanUnsatisfied vars cs a ≤ budget) ↔
      OPRFeasible vars cs (profileBase vars cs + budget) :=
  sat_to_OPR vars hn cs budget

theorem ancestral_semantics (cs : List (Clause α)) (t : BTree (Taxon α)) :
    (∃ es : ProfileExtension cs t, es.cost = treeScore cs t) ∧
      (∀ es : ProfileExtension cs t, treeScore cs t ≤ es.cost) :=
  ⟨profile_attains cs t, fun es => profile_lower es⟩

theorem input_certificate (vars : List α) (hn : vars.Nodup) (cs : List (Clause α)) :
    (skeleton vars).leaves.Nodup ∧
    (skeleton vars).leaves.length = 4 * vars.length + 2 ∧
    (∀ d ∈ unrootedDegrees vars, d ≤ 4) ∧
    (unrootedDegrees vars).length = 7 * vars.length + 2 ∧
    ((outputMatrix vars cs).map List.length).sum = cs.length * (4 * vars.length + 2) :=
  ⟨skeleton_leaves_nodup vars hn, skeleton_leaf_length vars, maximum_degree_four vars,
    input_vertex_count vars, output_matrix_entries vars cs⟩

theorem sparse_balanced_data (vars : List α) (c : Clause α) :
    (∀ bit : Bool, (((skeleton vars).leaves.map (character c)).count bit) =
      2 * vars.length + 1) ∧
    characterDistance vars c = 2 * clauseSize vars c :=
  ⟨balanced_character vars c, character_distance_formula vars c⟩

theorem local_influence (vars : List α) (χ : BinaryCharacter α) :
    2 * (activeVars vars χ).length ≤ siteDistance vars χ ∧
      (∀ ρ σ : α → Mode,
        (∀ v ∈ vars, active χ v = true → ρ v = σ v) →
        siteScore vars χ ρ = siteScore vars χ σ) :=
  ⟨active_distance_bound vars χ, fun ρ σ h => site_agree_active vars χ ρ σ h⟩


theorem unary_decomposition [DecidableEq α] (vars : List α) (hn : vars.Nodup)
    (cs : List (BinaryCharacter α)) (h : ∀ χ ∈ cs, (activeVars vars χ).length ≤ 1)
    (ρ : α → Mode) (budget : Nat) :
    binaryProfileScore cs (tree vars ρ) = constantCost (compileProfile vars cs) +
      (vars.map (fun v => bucketCost (compileProfile vars cs) v (ρ v))).sum ∧
    (BinaryOPRFeasible vars cs budget ↔
      binaryProfileScore cs (tree vars (optimizeProfile vars cs)) ≤ budget) :=
  ⟨profile_decomposition vars hn cs h ρ, unary_refinement_decision vars hn cs h budget⟩


theorem radius_three_algorithm [DecidableEq α] (vars : List α) (hn : vars.Nodup)
    (cs : List (BinaryCharacter α)) (h : ∀ χ ∈ cs, siteDistance vars χ ≤ 3)
    (budget : Nat) :
    BinaryOPRFeasible vars cs budget ↔
      binaryProfileScore cs (tree vars (optimizeProfile vars cs)) ≤ budget :=
  radius_three_decision vars hn cs h budget

end OPRChallenge
