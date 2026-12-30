module

public import OPR.Condition

set_option autoImplicit false

@[expose] public section
noncomputable section

namespace OPRChallenge
open OPR
open Finset
open scoped Classical

theorem fitch_attached_lower {t : BTree Bool} (e : Extension t) (parent : Bool) :
    (fitch t).1 + miss (fitch t).2 parent ≤
      e.cost + change parent e.root := by
  exact OPR.fitch_attached_lower e parent

theorem fitch_attached_attains (t : BTree Bool) (parent : Bool) :
    ∃ e : Extension t, e.cost + change parent e.root =
      (fitch t).1 + miss (fitch t).2 parent := by
  exact OPR.fitch_attached_attains t parent

theorem fitch_isLeast (t : BTree Bool) :
    (∃ e : Extension t, e.cost = (fitch t).1) ∧
      (∀ e : Extension t, (fitch t).1 ≤ e.cost) := by
  exact OPR.fitch_isLeast t

theorem unrooted_fitch_isLeast (b : Bool) (t : BTree Bool) :
    (∃ e : Extension t,
      e.cost + change b e.root = (fitch (.fork (.leaf b) t)).1) ∧
    (∀ e : Extension t,
      (fitch (.fork (.leaf b) t)).1 ≤ e.cost + change b e.root) := by
  exact OPR.unrooted_fitch_isLeast b t

theorem ancestral_semantics {α : Type}
    (cs : List (Clause α)) (t : BTree (Taxon α)) :
    (∃ es : ProfileExtension cs t, es.cost = treeScore cs t) ∧
      (∀ es : ProfileExtension cs t, treeScore cs t ≤ es.cost) := by
  exact OPR.ancestral_semantics cs t

theorem binary_profile_budget_iff {α : Type}
    (cs : List (BinaryCharacter α))
    (t : BTree (Taxon α)) (budget : Nat) :
    (∃ es : BinaryProfileExtension cs t, es.cost ≤ budget) ↔
      binaryProfileScore cs t ≤ budget := by
  exact OPR.binary_profile_budget_iff cs t budget

theorem clause_feasibility {α : Type}
    (vars : List α) (cs : List (Clause α)) (budget : Nat) :
    OPRFeasible vars cs budget ↔ BinaryOPRFeasible vars (cs.map character) budget := by
  exact OPR.clause_feasibility vars cs budget

theorem valid_shape_classification {α : Type}
    (shape : BTree Port) (h : ValidShape shape)
    (p q t : BTree α) :
    ∃ m : Mode, BTree.Same (graft shape p q t) (resolve m p q t) := by
  exact OPR.valid_shape_classification shape h p q t

theorem tree_refines {α : Type}
    (vars : List α) (ρ : α → Mode) :
    Skeleton.Refines (skeleton vars) (tree vars ρ) := by
  exact OPR.tree_refines vars ρ

theorem all_refinements {α : Type}
    [DecidableEq α] (vars : List α) (hn : vars.Nodup)
    {t : BTree (Taxon α)} (h : Skeleton.Refines (skeleton vars) t) :
    ∃ ρ : α → Mode, BTree.Same t (tree vars ρ) := by
  exact OPR.all_refinements vars hn h

theorem refinement_coverage {α : Type}
    [DecidableEq α] (vars : List α) (hn : vars.Nodup)
    {t : BTree (Taxon α)} (h : Skeleton.Refines (skeleton vars) t) :
    ∃ ρ : α → Mode, BTree.Same t (tree vars ρ) := by
  exact OPR.refinement_coverage vars hn h

theorem resolution_leaves {α : Type}
    (vars : List α) (ρ : α → Mode) :
    (tree vars ρ).leaves.Perm (skeleton vars).leaves := by
  exact OPR.resolution_leaves vars ρ

theorem degree_four_count {α : Type}
    (vars : List α) :
    (unrootedDegrees vars).count 4 = vars.length := by
  exact OPR.degree_four_count vars

theorem input_certificate {α : Type}
    (vars : List α) (hn : vars.Nodup) (cs : List (Clause α)) :
    (skeleton vars).leaves.Nodup ∧
    (skeleton vars).leaves.length = 4 * vars.length + 2 ∧
    (∀ d ∈ unrootedDegrees vars, d ≤ 4) ∧
    (unrootedDegrees vars).length = 7 * vars.length + 2 ∧
    ((outputMatrix vars cs).map List.length).sum = cs.length * (4 * vars.length + 2) := by
  exact OPR.input_certificate vars hn cs

theorem baseCost_formula {α : Type}
    (vars : List α) (c : Clause α) :
    baseCost vars c = 2 * vars.length - clauseSize vars c := by
  exact OPR.baseCost_formula vars c

theorem comb_fitch {α : Type}
    (vars : List α) (c : Clause α) (ρ : α → Mode) :
    fitch (BTree.map (character c) (comb vars ρ)) =
      (baseCost vars c, if satisfies vars c ρ then State.both else State.one) := by
  exact OPR.comb_fitch vars c ρ

theorem tree_fitch_score {α : Type}
    (vars : List α) (c : Clause α) (ρ : α → Mode) :
    (fitch (BTree.map (character c) (tree vars ρ))).1 =
      baseCost vars c + if satisfies vars c ρ then 0 else 1 := by
  exact OPR.tree_fitch_score vars c ρ

theorem exact_score {α : Type}
    (vars : List α) (cs : List (Clause α)) (ρ : α → Mode) :
    profileScore vars cs ρ = profileBase vars cs + unsatisfied vars cs ρ := by
  exact OPR.exact_score vars cs ρ

theorem sparse_balanced_data {α : Type}
    (vars : List α) (c : Clause α) :
    (∀ bit : Bool, (((skeleton vars).leaves.map (character c)).count bit) =
      2 * vars.length + 1) ∧
    characterDistance vars c = 2 * clauseSize vars c := by
  exact OPR.sparse_balanced_data vars c

theorem completion_score_le {α : Type}
    (vars : List α) (cs : List (Clause α))
    (ρ : α → Mode) :
    profileScore vars cs (booleanModes (complete ρ)) ≤ profileScore vars cs ρ := by
  exact OPR.completion_score_le vars cs ρ

theorem full_reduction {α : Type}
    [DecidableEq α] (vars : List α) (hn : vars.Nodup)
    (cs : List (Clause α)) (budget : Nat) :
    (∃ a : α → Bool, booleanUnsatisfied vars cs a ≤ budget) ↔
      OPRFeasible vars cs (profileBase vars cs + budget) := by
  exact OPR.full_reduction vars hn cs budget

theorem satisfiable_iff_OPR {α : Type}
    [DecidableEq α] (vars : List α) (hn : vars.Nodup)
    (cs : List (Clause α)) :
    (∃ a : α → Bool, ∀ c ∈ cs, clauseTrue vars c a = true) ↔
      OPRFeasible vars cs (profileBase vars cs) := by
  exact OPR.satisfiable_iff_OPR vars hn cs

theorem cut_balance {α : Type} [DecidableEq α]
    (vars : List α) (edges : List (Edge α)) (g : SignedGraph vars edges)
    (a : α → Bool) :
    2 * booleanUnsatisfied vars (cutClauses edges) a + cutSize edges a = 2 * vars.length := by
  exact OPR.cut_balance vars edges g a

theorem edge_count {α : Type} [DecidableEq α]
    (vars : List α) (edges : List (Edge α)) (g : SignedGraph vars edges) :
    edges.length = 2 * vars.length := by
  exact OPR.edge_count vars edges g

theorem edge_size {α : Type} [DecidableEq α]
    (vars : List α) (edges : List (Edge α)) (g : SignedGraph vars edges)
    (e : Edge α) (he : e ∈ edges) : clauseSize vars (edgeClause e) = 2 := by
  exact OPR.edge_size vars edges g e he

theorem cut_base {α : Type} [DecidableEq α]
    (vars : List α) (edges : List (Edge α)) (g : SignedGraph vars edges) :
    profileBase vars (cutClauses edges) = (2 * vars.length) * (2 * vars.length - 2) := by
  exact OPR.cut_base vars edges g

theorem cut_sparse {α : Type} [DecidableEq α]
    (vars : List α) (edges : List (Edge α)) (g : SignedGraph vars edges)
    (c : Clause α) (hc : c ∈ cutClauses edges) :
    (∀ b, ((skeleton vars).leaves.map (character c)).count b = 2 * vars.length + 1) ∧
      siteDistance vars (character c) = 4 := by
  exact OPR.cut_sparse vars edges g c hc

theorem distinct_characters {α : Type} [DecidableEq α]
    (vars : List α) (edges : List (Edge α))
    (g : SignedGraph vars edges) : (outputMatrix vars (cutClauses edges)).Nodup := by
  exact OPR.distinct_characters vars edges g

theorem column_errors {α : Type} [DecidableEq α]
    (vars : List α) (edges : List (Edge α)) (g : SignedGraph vars edges)
    (t : Taxon α) (ht : t ∈ (skeleton vars).leaves) :
    errors edges t = match t with
      | .left | .right => 0
      | .cherry .. => 2 := by
  exact OPR.column_errors vars edges g t ht

theorem distinct_taxa {α : Type} [DecidableEq α]
    (vars : List α) (edges : List (Edge α)) (g : SignedGraph vars edges) :
    ((skeleton vars).leaves.map (sequenceOf edges)).Nodup := by
  exact OPR.distinct_taxa vars edges g

theorem cut_reduction {α : Type} [DecidableEq α]
    (vars : List α) (edges : List (Edge α)) (g : SignedGraph vars edges)
    (k : Nat) (hk : k ≤ 2 * vars.length) :
    (∃ a : α → Bool, k ≤ cutSize edges a) ↔
      OPRFeasible vars (cutClauses edges)
        ((2 * vars.length) * (2 * vars.length - 2) + (2 * vars.length - k) / 2) := by
  exact OPR.cut_reduction vars edges g k hk

theorem passive_resolve {α : Type}
    (χ : BinaryCharacter α) (v : α) (m k : Mode)
    (t : BTree Bool) (h : active χ v = false) :
    fitch (resolve m ((cherry v false).map χ) ((cherry v true).map χ) t) =
      fitch (resolve k ((cherry v false).map χ) ((cherry v true).map χ) t) := by
  exact OPR.passive_resolve χ v m k t h

theorem site_agree_active {α : Type}
    (vars : List α) (χ : BinaryCharacter α) (ρ σ : α → Mode)
    (h : ∀ v ∈ vars, active χ v = true → ρ v = σ v) :
    siteScore vars χ ρ = siteScore vars χ σ := by
  exact OPR.site_agree_active vars χ ρ σ h

theorem active_distance_bound {α : Type}
    (vars : List α) (χ : BinaryCharacter α) :
    2 * (activeVars vars χ).length ≤ siteDistance vars χ := by
  exact OPR.active_distance_bound vars χ

theorem local_influence {α : Type}
    (vars : List α) (χ : BinaryCharacter α) :
    2 * (activeVars vars χ).length ≤ siteDistance vars χ ∧
      (∀ ρ σ : α → Mode,
        (∀ v ∈ vars, active χ v = true → ρ v = σ v) →
        siteScore vars χ ρ = siteScore vars χ σ) := by
  exact OPR.local_influence vars χ

theorem row_decomposition {α : Type}
    [DecidableEq α] (vars : List α) (hn : vars.Nodup)
    (rows : List (CharacterRow α)) (ρ : α → Mode)
    (h : ∀ r ∈ rows, ∀ v, r.owner = some v → v ∈ vars) :
    rowScore rows ρ = constantCost rows +
      (vars.map (fun v => bucketCost rows v (ρ v))).sum := by
  exact OPR.row_decomposition vars hn rows ρ h

theorem optimizeRows_correct {α : Type}
    [DecidableEq α] (vars : List α) (hn : vars.Nodup)
    (rows : List (CharacterRow α))
    (h : ∀ r ∈ rows, ∀ v, r.owner = some v → v ∈ vars) (ρ : α → Mode) :
    rowScore rows (optimizeRows rows) ≤ rowScore rows ρ := by
  exact OPR.optimizeRows_correct vars hn rows h ρ

theorem unary_decomposition {α : Type}
    [DecidableEq α] (vars : List α) (hn : vars.Nodup)
    (cs : List (BinaryCharacter α)) (h : ∀ χ ∈ cs, (activeVars vars χ).length ≤ 1)
    (ρ : α → Mode) (budget : Nat) :
    binaryProfileScore cs (tree vars ρ) = constantCost (compileProfile vars cs) +
      (vars.map (fun v => bucketCost (compileProfile vars cs) v (ρ v))).sum ∧
    (BinaryOPRFeasible vars cs budget ↔
      binaryProfileScore cs (tree vars (optimizeProfile vars cs)) ≤ budget) := by
  exact OPR.unary_decomposition vars hn cs h ρ budget

theorem radius_three_algorithm {α : Type}
    [DecidableEq α] (vars : List α) (hn : vars.Nodup)
    (cs : List (BinaryCharacter α)) (h : ∀ χ ∈ cs, siteDistance vars χ ≤ 3)
    (budget : Nat) :
    BinaryOPRFeasible vars cs budget ↔
      binaryProfileScore cs (tree vars (optimizeProfile vars cs)) ≤ budget := by
  exact OPR.radius_three_algorithm vars hn cs h budget

theorem conditioned_score {α : Type} [DecidableEq α]
    (vars fixed : List α) (cs : List (BinaryCharacter α))
    (h : covers vars fixed cs) (σ ρ : α → Mode) :
    binaryProfileScore cs (tree vars (pin fixed σ ρ)) =
      rowScore (cs.map (conditionedRow vars fixed σ)) ρ := by
  exact OPR.conditioned_score vars fixed cs h σ ρ

theorem conditioned_best {α : Type} [DecidableEq α]
    (vars fixed : List α) (hn : vars.Nodup)
    (cs : List (BinaryCharacter α)) (h : covers vars fixed cs) (σ ρ : α → Mode) :
    binaryProfileScore cs (tree vars (conditioned vars fixed cs σ)) ≤
      binaryProfileScore cs (tree vars (pin fixed σ ρ)) := by
  exact OPR.conditioned_best vars fixed hn cs h σ ρ

theorem search_le {α : Type} [DecidableEq α]
    (f : (α → Mode) → Nat) (fixed : List α) (σ ρ : α → Mode) :
    (searchModes f fixed σ).2 = f (searchModes f fixed σ).1 ∧
      (searchModes f fixed σ).2 ≤ f (pin fixed ρ σ) := by
  exact OPR.search_le f fixed σ ρ

theorem cover_optimizer {α : Type} [DecidableEq α]
    (vars fixed : List α) (hn : vars.Nodup)
    (cs : List (BinaryCharacter α)) (h : covers vars fixed cs) (ρ : α → Mode) :
    binaryProfileScore cs (tree vars (optimizeCover vars fixed cs)) ≤
      binaryProfileScore cs (tree vars ρ) := by
  exact OPR.cover_optimizer vars fixed hn cs h ρ

theorem cover_decision {α : Type} [DecidableEq α]
    (vars fixed : List α) (hn : vars.Nodup)
    (cs : List (BinaryCharacter α)) (h : covers vars fixed cs) (budget : Nat) :
    BinaryOPRFeasible vars cs budget ↔
      binaryProfileScore cs (tree vars (optimizeCover vars fixed cs)) ≤ budget := by
  exact OPR.cover_decision vars fixed hn cs h budget

theorem score_lipschitz {α : Type}
    (t : BTree α) (χ ψ : α → Bool) :
    (fitch (t.map χ)).1 ≤ (fitch (t.map ψ)).1 + discrepancy t χ ψ := by
  exact OPR.score_lipschitz t χ ψ

theorem one_site_bounds {α : Type}
    (vars : List α) (ρ : α → Mode) (χ : BinaryCharacter α) :
    siteScore vars χ ρ ≤ 2 * vars.length + 1 + siteDistance vars χ ∧
    2 * vars.length + 1 ≤ siteScore vars χ ρ + siteDistance vars χ := by
  exact OPR.one_site_bounds vars ρ χ

theorem aggregate_bounds {α : Type}
    (vars : List α) (ρ : α → Mode) (cs : List (BinaryCharacter α)) :
    binaryProfileScore cs (tree vars ρ) ≤
      cs.length * (2 * vars.length + 1) + totalDistance vars cs ∧
    cs.length * (2 * vars.length + 1) ≤
      binaryProfileScore cs (tree vars ρ) + totalDistance vars cs := by
  exact OPR.aggregate_bounds vars ρ cs

theorem aggregate_radius {α : Type}
    (vars : List α) (cs : List (BinaryCharacter α)) (r : Nat)
    (h : ∀ χ ∈ cs, siteDistance vars χ ≤ r) : totalDistance vars cs ≤ cs.length * r := by
  exact OPR.aggregate_radius vars cs r h

theorem ratio_bound {α : Type}
    (vars : List α) (ρ σ : α → Mode) (cs : List (BinaryCharacter α))
    (q : Nat) (h : (2 * q + 1) * totalDistance vars cs ≤ cs.length * (2 * vars.length + 1)) :
    q * binaryProfileScore cs (tree vars ρ) ≤ (q + 1) * binaryProfileScore cs (tree vars σ) := by
  exact OPR.ratio_bound vars ρ σ cs q h

theorem total_tolerance {α : Type}
    (vars : List α) (cs : List (BinaryCharacter α)) (r q : Nat)
    (h : ∀ χ ∈ cs, siteDistance vars χ ≤ r)
    (hs : (2 * q + 1) * r ≤ 2 * vars.length + 1) :
    (2 * q + 1) * totalDistance vars cs ≤ cs.length * (2 * vars.length + 1) := by
  exact OPR.total_tolerance vars cs r q h hs

theorem all_cover {α : Type} [DecidableEq α]
    (vars : List α) (cs : List (BinaryCharacter α)) : covers vars vars cs := by
  exact OPR.all_cover vars cs

theorem approximation {α : Type} [DecidableEq α]
    (vars : List α) (hn : vars.Nodup)
    (cs : List (BinaryCharacter α)) (r q : Nat) (h : ∀ χ ∈ cs, siteDistance vars χ ≤ r)
    (t : BTree (Taxon α)) (ht : Skeleton.Refines (skeleton vars) t)
    (es : BinaryProfileExtension cs t) :
    q * binaryProfileScore cs (tree vars (approximate vars cs r q)) ≤ (q + 1) * es.cost := by
  exact OPR.approximation vars hn cs r q h t ht es

end OPRChallenge
