module

public import Regularization.Equivalence
public import Regularization.Realization
public import Regularization.Verified

public noncomputable section

namespace Regularization

variable {Leaf : Type*} [Fintype Leaf] [DecidableEq Leaf]

theorem exact_realization (view : PairMask Leaf → PairMask Leaf → Prop)
    (t : MaskTable Leaf) :
    ExactView view t ↔ ∃ G : DAG Leaf, G.sparse = view ∧ G.table = t := by
  constructor
  · rintro ⟨hc,hr⟩
    obtain ⟨G,rfl⟩ := (table_realization t).mp hc
    refine ⟨G,?_,rfl⟩
    exact funext fun p => funext fun q =>
      propext ((sparse_readout G p q).symm.trans (hr p q))
  · rintro ⟨G,rfl,rfl⟩
    exact graph_exact G

theorem exact_consistency (view : PairMask Leaf → PairMask Leaf → Prop) :
    (∃ G : DAG Leaf, G.sparse = view) ↔ ExactView view (leastTable view) := by
  constructor
  · rintro ⟨G,rfl⟩
    exact leastTable_exact_of_exists (graph_exact G)
  · intro h
    obtain ⟨G,hg,_⟩ := (exact_realization view _).mp h
    exact ⟨G,hg⟩

theorem support_spectrum (view : PairMask Leaf → PairMask Leaf → Prop)
    (hc : ExactView view (leastTable view)) (ps : Finset (PairMask Leaf))
    (fresh : ∀ p ∈ ps, leastTable view p = none) :
    (∃ G : DAG Leaf, G.sparse = view ∧
      ∀ p, G.table p ≠ none ↔ leastTable view p ≠ none ∨ p ∈ ps) ↔
        ∀ p ∈ ps, ExactView view (AddSupport (leastTable view) p) := by
  constructor
  · rintro ⟨G,hs,h⟩ p hp
    have hne : G.table p ≠ none := (h p).mpr (Or.inr hp)
    obtain ⟨a,ha⟩ := Option.ne_none_iff_exists'.mp hne
    exact (support_possible view p (fresh p hp)).mpr ⟨_,_,hs ▸ graph_exact G,ha⟩
  · intro h
    have realized := (jointly_possible view hc ps fresh).mpr h
    obtain ⟨G,hs,ht⟩ := (exact_realization view _).mp realized
    refine ⟨G,hs,fun p => ?_⟩
    rw [ht]
    by_cases hp : p ∈ ps <;> simp [addPairs,hp]

/-- Identifiability of the retained labelled reachability order among all finite DAGs. -/
theorem regularization_criterion (G : DAG Leaf) :
    (∀ H : DAG Leaf, H.sparse = G.sparse → H.regIso G) ↔ NoChange G.sparse := by
  have h := graph_exact G
  have least := least_table_uniqueness G.sparse ⟨_,h⟩
  constructor
  · intro all
    have constancy (t : MaskTable Leaf) (ht : ExactView G.sparse t) :
        ClusterFamily t = ClusterFamily G.table := by
      obtain ⟨H,hs,rfl⟩ := (exact_realization _ _).mp ht
      exact (retained_isomorphism H G).mp (all H hs)
    exact least.mp fun t ht =>
      (constancy t ht).trans (constancy _ (leastTable_exact_of_exists h)).symm
  · intro hc H he
    have hh : ExactView G.sparse H.table := he ▸ graph_exact H
    exact (retained_isomorphism H G).mpr ((least.mpr hc _ hh).trans (least.mpr hc _ h).symm)

/-- Equality of full LCA data and equality of regularizations have the same uniqueness test. -/
theorem full_criterion (G : DAG Leaf) :
    (∀ H : DAG Leaf, H.sparse = G.sparse → H.full = G.full) ↔ NoChange G.sparse := by
  constructor
  · intro all
    apply (regularization_criterion G).mp
    intro H he
    apply (retained_isomorphism H G).mpr
    exact congrArg ClusterFamily ((full_iff_table H G).mp (all H he))
  · intro hc H he
    have hh : ExactView G.sparse H.table := he ▸ graph_exact H
    exact (full_iff_table H G).mpr ((no_change_forces_table G.sparse hc _ hh).trans
      (no_change_forces_table G.sparse hc _ (graph_exact G)).symm)

end Regularization
