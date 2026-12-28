module

public import ReticulateTargets.Finite

set_option autoImplicit false

@[expose] public section

namespace ReticulateTargets
open Finset Relation

namespace Proof

noncomputable section

open scoped Classical

/-- Closure of level one and existence of tree-child reductions (`thm:targets`). -/
theorem level_one_targets_tree_child (N M : Network) (hN : LevelOne N) (hM : Subnetwork N M) :
    LevelOne M ∧ M.TreeChild ∧ ∃ S : List Pair, MinimalReduction M S ∧ TreeChildSequence S := by
  have l := sub_level hN hM
  exact ⟨l,Network.level_tc l,level_row l⟩

/-- An uncovered reticulate target on two leaves (`thm:finite`). -/
theorem nonterminal_obstruction (N : Network) (hN : LevelOne N) (hwide : ¬ShortArms N) :
    ∃ M : Network, Subnetwork N M ∧ M.leaves.card = 2 ∧ M.reticulations.card = 1 ∧
      ∀ S : List Pair, MinimalReduction N S → ¬Reduced N M S false := by
  obtain ⟨T,d,c,r,t⟩ := wide_miss hN hwide
  exact ⟨T,d.sub hN.1,c,r rfl,fun S m => t S m (by simp)⟩

/-- A common survivor for any single short-arm target (`thm:finite`). -/
theorem short_arm_common_survivor (N M : Network) (hN : LevelOne N)
    (hshort : ShortArms N) (hM : Subnetwork N M) :
    ∃ S : List Pair, MinimalReduction N S ∧ Reduced N M S true := by
  obtain ⟨T,d,j⟩ := (Network.sub_iff hN.1).mp hM
  obtain ⟨S,m,t⟩ := short_common hN hshort T d
  exact ⟨_,m,(Network.iso_reduced j (d.binary hN.1) _ _ _).mpr t⟩

/-- Finiteness criterion for orchard rows (`thm:finite`). -/
theorem finite_orchard_subnetwork_cover (N : Network) (hN : LevelOne N) :
    FiniteCover N false ↔ ShortArms N := by
  exact ⟨fun f => by_contra fun w => (wide_miss hN w).infinite hN.1 f,
    fun s => (short_common hN s).ordinary hN.1⟩

/-- Finiteness criterion for tree-child rows (`thm:tcs`). -/
theorem finite_tcs_subnetwork_cover (N : Network) (hN : LevelOne N) :
    FiniteCover N true ↔ N.reticulations = ∅ ∨ RootTriangleOnly N := by
  constructor
  · exact fun f => by_contra fun b => (bad_miss hN b).infinite hN.1 f
  intro g
  obtain ⟨_,_,⟨F,q,_⟩,_⟩ := good_optimal hN g
  exact ⟨F,q⟩

/-- A two-leaf obstruction to a tree-child cover (`thm:tcs`). -/
theorem tcs_subnetwork_obstruction (N : Network) (hN : LevelOne N)
    (hretic : N.reticulations ≠ ∅) (hbad : ¬RootTriangleOnly N) :
    ∃ M : Network, Subnetwork N M ∧ M.leaves.card = 2 ∧
      ∀ S : List Pair, MinimalReduction N S → TreeChildSequence S → ¬Reduced N M S false := by
  obtain ⟨T,d,c,_,t⟩ := bad_miss hN (not_or.mpr ⟨hretic,hbad⟩)
  exact ⟨T,d.sub hN.1,c,fun S m tc => t S m (fun _ => tc)⟩

/-- Equality of the finite optima (`thm:tcs`). -/
theorem equal_finite_subnetwork_optima (N : Network) (hN : LevelOne N)
    (hgood : N.reticulations = ∅ ∨ RootTriangleOnly N) :
    ∃ k : ℕ, Optimal N false false k ∧ Optimal N false true k := by
  exact good_optimal hN hgood

end
end Proof
end ReticulateTargets
