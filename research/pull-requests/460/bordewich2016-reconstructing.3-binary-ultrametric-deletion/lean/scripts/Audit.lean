module
public meta import Lean.Elab.Command
import all BinaryUltrametricDeletion.Bridge
import all BinaryUltrametricDeletion.Defs
import all BinaryUltrametricDeletion.Main
import all BinaryUltrametricDeletion.Network
import all BinaryUltrametricDeletion.Reduction
import all BinaryUltrametricDeletion.Tree
import all BinaryUltrametricDeletion.Solution

/-! Future enforcing axiom audit; not executed. Challenge is not imported. -/
open Lean Elab Command
namespace BinaryUltrametricDeletionAudit
meta def permitted : List Name := [``propext, ``Quot.sound, ``Classical.choice]
meta def targets : List Name :=
  [``BinaryUltrametricDeletionChallenge.reductionDistance_self,
    ``BinaryUltrametricDeletionChallenge.reductionDistance_symm,
    ``BinaryUltrametricDeletionChallenge.reductionDistance_bounds,
    ``BinaryUltrametricDeletionChallenge.reductionDistance_pos,
    ``BinaryUltrametricDeletionChallenge.reductionDistance_strict_triangle,
    ``BinaryUltrametricDeletionChallenge.canonicalDistance_ultra,
    ``BinaryUltrametricDeletionChallenge.canonicalDistance_no_equilateral,
    ``BinaryUltrametricDeletionChallenge.card_coverDeletions,
    ``BinaryUltrametricDeletionChallenge.card_deletionCover_le,
    ``BinaryUltrametricDeletionChallenge.card_retained,
    ``BinaryUltrametricDeletionChallenge.cover_iff_complement_independent,
    ``BinaryUltrametricDeletionChallenge.retained_cover_size_independentComplement,
    ``BinaryUltrametricDeletionChallenge.coverAtMost_iff_independentAtLeast,
    ``BinaryUltrametricDeletionChallenge.deletionCover_isVertexCover,
    ``BinaryUltrametricDeletionChallenge.reductionDistance_eq_canonical_of_cover,
    ``BinaryUltrametricDeletionChallenge.ultraDeletionAtMost_iff_coverAtMost,
    ``BinaryUltrametricDeletionChallenge.ultraDeletion_minimum_iff_cover_minimum,
    ``BinaryUltrametricDeletionChallenge.full_ultrametric_iff_edgeless,
    ``BinaryUltrametricDeletionChallenge.edgeLength_pos,
    ``BinaryUltrametricDeletionChallenge.rootPathLength_eq,
    ``BinaryUltrametricDeletionChallenge.pairPathLength_eq,
    ``BinaryUltrametricDeletionChallenge.canonical_tree_witness,
    ``BinaryUltrametricDeletionChallenge.singleton_impliesUltra,
    ``BinaryUltrametricDeletionChallenge.distanceSet_self,
    ``BinaryUltrametricDeletionChallenge.displaysSingleton_of_offDiagonal,
    ``BinaryUltrametricDeletionChallenge.hasDAGRealization_isUltraOn,
    ``BinaryUltrametricDeletionChallenge.positiveBinaryTree_hasPositiveDAGRealization,
    ``BinaryUltrametricDeletionChallenge.positiveBinaryDAG_hasDAGRealization,
    ``BinaryUltrametricDeletionChallenge.positiveBinaryTree_hasDAGRealization,
    ``BinaryUltrametricDeletionChallenge.dag_deletion_gives_cover,
    ``BinaryUltrametricDeletionChallenge.coverDeletions_hasPositiveBinaryTree,
    ``BinaryUltrametricDeletionChallenge.coverDeletions_hasPositiveBinaryDAG,
    ``BinaryUltrametricDeletionChallenge.dagDeletionAtMost_iff_coverAtMost,
    ``BinaryUltrametricDeletionChallenge.positiveBinaryDAG_budget_iff_coverAtMost,
    ``BinaryUltrametricDeletionChallenge.dagDeletion_minimum_iff_cover_minimum,
    ``BinaryUltrametricDeletionChallenge.normalize_dag_deletion,
    ``BinaryUltrametricDeletionChallenge.realization_class_budget_iff,
    ``BinaryUltrametricDeletionChallenge.realization_class_minimum_iff,
    ``BinaryUltrametricDeletionChallenge.realization_class_full_iff_edgeless]

elab "#audit_binary_ultrametric_deletion" : command => do
  let env ← getEnv
  let mut all : NameSet := {}
  for m in env.header.moduleNames, d in env.header.moduleData do
    if (`BinaryUltrametricDeletion).isPrefixOf m && m != `BinaryUltrametricDeletion.Challenge then
      for c in d.constNames do
        all := all.insert c
  for t in targets do
    all := all.insert t
  for declaration in all do
    let axioms ← liftCoreM <| collectAxioms declaration
    if axioms.any (!permitted.contains ·) then
      throwError m!"Non-permitted dependencies for {declaration}: {axioms}"
  logInfo m!"Executed axiom audit for {targets.length} targets and {all.size} declarations."
end BinaryUltrametricDeletionAudit
#audit_binary_ultrametric_deletion
