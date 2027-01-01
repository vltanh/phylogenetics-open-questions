/-
Coalescent comparison adapted for the arbitrary alphabet statements from
formal-phylogenetics/lean4-caster, Caster/BridgeTrees.lean, revision
6911189d039b746e16dbf28a315fe186d71cf9ef (Apache-2.0), which adapts
Wastral/ChallengeBridge.lean of lean4-wastral, f3f51d3 (Apache-2.0).
-/
module

public import CasterGTR.Defs
public import CasterGTR.Reference
public import CasterGTR.Reversal
public import CasterGTR.PairEstimate

/-! # The full coalescent in the statement and in the proof

Map each partial genealogy to a timed tree. Induction on the number of
lineages handles coalescence within one population. Induction on the
species clusters then identifies the output tree and its branch lengths.
-/

@[expose] public noncomputable section

open Finset MeasureTheory
namespace CasterGTRStatement.Comparison

section Rooted

variable {X : Type*}

def toGeneTree : TreeModel.RootedTree X → Phylogenetics.GeneTree X
  | .leaf x => .leaf x
  | .node l r => .node (toGeneTree l) (toGeneTree r)

theorem toGeneTree_leaves : ∀ t : TreeModel.RootedTree X, (toGeneTree t).leaves = t.leaves
  | .leaf _ => rfl
  | .node l r => by
    simp only [toGeneTree, Phylogenetics.GeneTree.leaves, TreeModel.RootedTree.leaves,
      toGeneTree_leaves l, toGeneTree_leaves r]

variable [DecidableEq X]

theorem toGeneTree_leafSet (t : TreeModel.RootedTree X) :
    (toGeneTree t).leafSet = t.leafSet := by
  simp only [Phylogenetics.GeneTree.leafSet, TreeModel.RootedTree.leafSet, toGeneTree_leaves]

theorem toGeneTree_clusters :
    ∀ t : TreeModel.RootedTree X, (toGeneTree t).clusters = t.clusters
  | .leaf _ => rfl
  | .node l r => by
    simp only [toGeneTree, Phylogenetics.GeneTree.clusters, TreeModel.RootedTree.clusters,
      toGeneTree_leafSet, toGeneTree_clusters l, toGeneTree_clusters r]

def toLibTimedTree (T : TreeModel.TimedTree X) : Wastral.TimedTree X :=
  ⟨toGeneTree T.tree, T.height⟩

omit [DecidableEq X] in
theorem toLibTimedTree_leaf (x : X) (h : ℝ) :
    toLibTimedTree (TreeModel.TimedTree.leaf x h) = Wastral.TimedTree.leaf x h := rfl

theorem toLibTimedTree_join (u v : TreeModel.TimedTree X) (t : ℝ) :
    toLibTimedTree (u.join v t) = (toLibTimedTree u).join (toLibTimedTree v) t := by
  simp only [toLibTimedTree, TreeModel.TimedTree.join, Wastral.TimedTree.join, toGeneTree,
    toGeneTree_leafSet, toGeneTree_clusters]

theorem toLibTimedTree_clusters (T : TreeModel.TimedTree X) :
    (toLibTimedTree T).tree.clusters = T.tree.clusters :=
  toGeneTree_clusters T.tree

theorem parentHeight_eq (T : TreeModel.TimedTree X) (C : Finset X) :
    T.parentHeight C = (toLibTimedTree T).parentHeight C := by
  simp only [TreeModel.TimedTree.parentHeight, Wastral.TimedTree.parentHeight,
    toLibTimedTree_clusters]
  rfl

end Rooted

/-! ### Kingman's coalescent in one population -/

section Population

variable {X : Type*} [DecidableEq X]

theorem lineagePairs_eq (n : ℕ) : TreeModel.lineagePairs n = Wastral.lineagePairs n := rfl

theorem map_mergeLineages (ls : List (TreeModel.TimedTree X)) (i j : ℕ) (t : ℝ) :
    (TreeModel.mergeLineages ls i j t).map toLibTimedTree =
      Wastral.mergeLineages (ls.map toLibTimedTree) i j t := by
  unfold TreeModel.mergeLineages Wastral.mergeLineages
  rw [List.getElem?_map, List.getElem?_map]
  rcases ls[i]? with _ | u <;> rcases ls[j]? with _ | v <;>
    simp [List.eraseIdx_map, toLibTimedTree_join]

theorem map_coalesceIn (wait : ℕ → ℝ) (pick : ℕ → ℕ) (top : WithTop ℝ) (steps : ℕ) (t : ℝ)
    (ls : List (TreeModel.TimedTree X)) :
    (TreeModel.coalesceIn wait pick top steps t ls).map toLibTimedTree =
      Wastral.coalesceIn wait pick top steps t (ls.map toLibTimedTree) := by
  induction steps generalizing t ls with
  | zero => rfl
  | succ n ih =>
    simp only [TreeModel.coalesceIn, Wastral.coalesceIn, List.length_map, lineagePairs_eq]
    split_ifs
    · rw [ih, map_mergeLineages]
    · rfl

theorem map_coalescePopulation (wait : ℕ → ℝ) (pick : ℕ → ℕ) (top : WithTop ℝ) (t : ℝ)
    (ls : List (TreeModel.TimedTree X)) :
    (TreeModel.coalescePopulation wait pick top t ls).map toLibTimedTree =
      Wastral.coalescePopulation wait pick top t (ls.map toLibTimedTree) := by
  simp only [TreeModel.coalescePopulation, Wastral.coalescePopulation, map_coalesceIn,
    List.length_map]

end Population

/-! ### Species trees and the multispecies coalescent -/

section MSC

variable {X : Type*} [Fintype X] [DecidableEq X]

def toLibSpeciesTree (σ : TreeModel.SpeciesTree X) : Phylogenetics.SpeciesTree X where
  clusters := σ.clusters
  univ_mem := σ.univ_mem
  singleton_mem := σ.singleton_mem
  nonempty_of_mem := σ.nonempty_of_mem
  laminar := σ.laminar
  length := σ.length
  length_pos := σ.length_pos

@[simp] theorem toLibSpeciesTree_clusters (σ : TreeModel.SpeciesTree X) :
    (toLibSpeciesTree σ).clusters = σ.clusters := rfl

theorem isBinary_toLibSpeciesTree {σ : TreeModel.SpeciesTree X} (hσ : σ.IsBinary) :
    (toLibSpeciesTree σ).IsBinary := hσ

theorem unroot_eq (G : Finset (Finset X)) : TreeModel.unroot G = Phylogenetics.unroot G := rfl

theorem isBinaryTree_iff (T : Finset (Finset X)) :
    TreeModel.IsBinaryTree T ↔ Phylogenetics.IsBinaryTree T := Iff.rfl

theorem quartetSupport_eq (w : TreeModel.QuartetTree X → ℝ) (T : Finset (Finset X)) :
    TreeModel.quartetSupport w T = Phylogenetics.quartetSupport (X := X) w T := rfl

theorem speciesHeight_eq (σ : TreeModel.SpeciesTree X) (S : Finset X) :
    TreeModel.speciesHeight σ S = Wastral.speciesHeight (toLibSpeciesTree σ) S := rfl

theorem populationTop_eq (σ : TreeModel.SpeciesTree X) (A : Finset X) :
    TreeModel.populationTop σ A = Wastral.populationTop (toLibSpeciesTree σ) A := rfl

theorem mscBranchAt_eq (σ : TreeModel.SpeciesTree X) (C : Finset X) (h : ℝ) :
    TreeModel.mscBranchAt σ C h = Wastral.mscBranchAt (toLibSpeciesTree σ) C h := rfl

omit [DecidableEq X] in
theorem wait_eq (ω : TreeModel.MSCSources X) (A : Finset X) (n : ℕ) :
    ω.wait A n = Wastral.MSCSources.wait ω A n := rfl

omit [DecidableEq X] in
theorem pick_eq (ω : TreeModel.MSCSources X) (A : Finset X) (n : ℕ) :
    ω.pick A n = Wastral.MSCSources.pick ω A n := rfl

omit [DecidableEq X] in
theorem mscSourcesLaw_eq : TreeModel.mscSourcesLaw X = Wastral.mscSourcesLaw X := rfl

theorem map_mscLineages (σ : TreeModel.SpeciesTree X) (ω : TreeModel.MSCSources X)
    (A : Finset X) :
    (TreeModel.mscLineages σ ω A).map toLibTimedTree =
      Wastral.mscLineages (toLibSpeciesTree σ) ω A := by
  induction h : A.card using Nat.strong_induction_on generalizing A with
  | _ n ih =>
    rw [TreeModel.mscLineages.eq_1, Wastral.mscLineages.eq_1, map_coalescePopulation,
      List.map_append, List.map_flatMap]
    congr 2
    · split_ifs <;> simp [toLibTimedTree_leaf, speciesHeight_eq]
    · rw [List.flatMap_subtype (g := fun B => (TreeModel.mscLineages σ ω B).map
          toLibTimedTree) fun _ _ => rfl,
        List.flatMap_subtype (g := fun B => Wastral.mscLineages (toLibSpeciesTree σ) ω B)
          fun _ _ => rfl, List.unattach_attach, List.unattach_attach]
      refine List.flatMap_congr fun B hB => ?_
      have hBA : B ⊂ A := (Finset.mem_filter.1 (Finset.mem_toList.1 hB)).2.1
      exact ih _ (h ▸ Finset.card_lt_card hBA) B rfl

theorem toLibTimedTree_mscGeneTree (σ : TreeModel.SpeciesTree X)
    (ω : TreeModel.MSCSources X) :
    toLibTimedTree (TreeModel.mscGeneTree σ ω) =
      Wastral.mscGeneTree (toLibSpeciesTree σ) ω := by
  rw [TreeModel.mscGeneTree, Wastral.mscGeneTree, ← map_mscLineages]
  exact List.headD_map.symm

theorem mscSuLength_eq (σ : TreeModel.SpeciesTree X) (ρ : TreeModel.MSCRateField X)
    (T : TreeModel.TimedTree X) :
    TreeModel.mscSuLength σ ρ T =
      Wastral.mscSuLength (toLibSpeciesTree σ) ρ (toLibTimedTree T) := by
  funext C
  simp only [TreeModel.mscSuLength, Wastral.mscSuLength, parentHeight_eq]
  rfl

end MSC

open TreeModel
variable {X α Ω : Type*} [Fintype X] [DecidableEq X] [Fintype α] [DecidableEq α]
  [MeasurableSpace Ω] {ν : Measure Ω} {ρ : Ω → TreeModel.MSCRateField X}

omit [Fintype X] [DecidableEq X] in
theorem rates (hr : TreeModel.IsRateLaw ν ρ) : Caster.IsRateLaw ν ρ :=
  ⟨hr.probability, hr.measurable, hr.pos, hr.intervalIntegrable⟩

omit [Fintype X] [DecidableEq X] in
theorem independent {m : Finset X → MeasurableSpace Ω} (hi : TreeModel.Independent ν ρ m) :
    CasterGTR.Calibration.Mixed.Independent ν ρ m := ⟨hi.sub, hi.ind, hi.localMeasurable⟩

omit [MeasurableSpace Ω] in
theorem siteMass_eq (σ : SpeciesTree X) (ρ : Ω → MSCRateField X)
    (π : Ω → α → ℝ) (Q : Ω → Matrix α α ℝ) :
    siteMass σ ρ π Q = CasterGTR.siteMass (toLibSpeciesTree σ) ρ π Q := by
  funext p x
  rw [siteMass, CasterGTR.siteMass, ← toLibTimedTree_mscGeneTree, toLibTimedTree_clusters,
    mscSuLength_eq]
  rfl

omit [MeasurableSpace Ω] in
theorem pairMass_eq (σ : SpeciesTree X) (ρ : Ω → MSCRateField X)
    (π : Ω → α → ℝ) (Q : Ω → Matrix α α ℝ) :
    pairMass σ ρ π Q = CasterGTR.pairMass (toLibSpeciesTree σ) ρ π Q := by
  funext p x
  rw [pairMass, siteMass_eq]
  rfl

variable [MeasurableSpace α]

theorem geneLaw_eq (σ : SpeciesTree X) (ρ : Ω → MSCRateField X)
    (π : α → ℝ) (Q : Matrix α α ℝ) :
    geneLaw σ ν ρ π Q = CasterGTR.Repeated.geneLaw (toLibSpeciesTree σ) ν ρ π Q := by
  unfold geneLaw
  simp_rw [siteMass_eq]
  rfl

theorem pairLaw_eq (σ : SpeciesTree X) (ρ : Ω → MSCRateField X)
    (π : Ω → α → ℝ) (Q : Ω → Matrix α α ℝ) :
    pairLaw σ ν ρ π Q = CasterGTR.pairLaw (toLibSpeciesTree σ) ν ρ π Q := by
  unfold pairLaw
  simp_rw [pairMass_eq]
  rfl

end CasterGTRStatement.Comparison
