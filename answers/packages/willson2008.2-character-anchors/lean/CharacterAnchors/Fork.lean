module

public import CharacterAnchors.Orient

set_option autoImplicit false

@[expose] public section

namespace CharacterAnchors

open Finset Relation

variable {n : ℕ} {N : Network n} {x p q : Fin n} {i j : ℕ}

lemma forced_child_set (h : SimpleHomoplasy N) (hh : Hybrid N x) (xp : x ≠ p)
    (pi : support N i = {x,p}) (o : i ∈ N.origin p) :
    Children N p = {x} ∧ Arc N p x := by
  obtain ⟨c,children,pc,path⟩ := pair_child h xp pi o
  have eq := end_hybrid path hh
  subst c
  exact ⟨children,pc⟩

lemma forced_leaf (h : SimpleHomoplasy N) (act : ActiveParents N)
    (xp : x ≠ p) (xq : x ≠ q) (pq : p ≠ q)
    (pi : support N i = {x,p}) (qj : support N j = {x,q})
    (px : Anc N p x) (qx : Anc N q x)
    (cover : inherited N x ⊆ N.mutated p ∪ N.mutated q) : Leaf N x := by
  by_cases positive : (N.origin x).Nonempty
  · obtain ⟨k,ok⟩ := positive
    have priv : k ∈ privateSites N x := by
      by_contra ne
      have old : k ∈ inherited N x := mem_sdiff.mpr ⟨h.2.1 _ ok,ne⟩
      rcases mem_union.mp (cover old) with hp|hq
      · exact origin_carriers h px xp ok hp
      exact origin_carriers h qx xq ok hq
    exact ((privateAtLeaf h (pair_mem pi).1.1).mp (mem_filter.mp priv).2).1
  apply eq_empty_iff_forall_notMem.mpr
  intro d hd
  have e := child_iff.mp hd
  exact backward h.1 e (cannot_branch h act pi qj pq e positive
    (pair_mem pi).1.2 (pair_mem qj).1.2)

theorem recognizeFork {n : ℕ} {N : Network n} {x p q : Fin n}
    (h : SimpleHomoplasy N) (hk : AtMostTwo N) (pos : PositiveNormals N)
    (act : ActiveParents N) (f : LabeledFork N x p q) : TerminalFork N x p q := by
  obtain ⟨xp,xq,pq,⟨i,pi⟩,⟨j,qj⟩,eq⟩ := f
  obtain ⟨o,px⟩ := resolved_pair h pos act xp pq pi qj
    (by rw [eq]; exact subset_union_left)
  obtain ⟨z,qx⟩ := resolved_pair h pos act xq pq.symm qj pi
    (by rw [eq]; exact subset_union_right)
  have hh := parent_forced_hybrid h act xp xq pq pi qj o z eq.le
  obtain ⟨first,ep⟩ := forced_child_set h hh xp pi o
  obtain ⟨second,eq'⟩ := forced_child_set h hh xq qj z
  exact ⟨forced_leaf h act xp xq pq pi qj px qx eq.le,hh,
    (pair_parents hk pq ep eq').2,first,second⟩

lemma sole_child_support (h : SimpleHomoplasy N) (hl : Leaf N x) (hp : Children N p = {x})
    (o : i ∈ N.origin p) : support N i = {x,p} := by
  have px := child_iff.mp (show x ∈ Children N p by simp [hp])
  have obs := h.1.2.2.2.1 p (by simp [hp])
  ext a
  rw [mem_insert,mem_singleton]
  constructor
  · intro ha
    have pa := origin_ancestor h o (mem_support.mp ha).2
    rcases pa.cases_head with eq | ⟨u,pu,ua⟩
    · exact .inr eq.symm
    have edge := child_iff.mpr pu
    rw [hp,mem_singleton] at edge
    subst u
    exact .inl (terminal hl ua).symm
  rintro (rfl | rfl)
  · exact mem_support.mpr ⟨leaf_observed h.1 hl,immediate h o px⟩
  exact mem_support.mpr ⟨obs,h.2.1 _ o⟩

theorem fullTransmissionIff {n : ℕ} {N : Network n} {x p q : Fin n}
    (h : SimpleHomoplasy N) (hk : AtMostTwo N) (pos : PositiveNormals N)
    (act : ActiveParents N) :
    LabeledFork N x p q ↔ TerminalFork N x p q ∧
      N.mutated p ∪ N.mutated q ⊆ N.mutated x := by
  constructor
  · intro f
    refine ⟨recognizeFork h hk pos act f,?_⟩
    rw [← f.2.2.2.2.2]
    exact sdiff_subset
  rintro ⟨⟨hl,hh,he,pc,qc⟩,sub⟩
  have px := child_iff.mp (show x ∈ Children N p by simp [pc])
  have qx := child_iff.mp (show x ∈ Children N q by simp [qc])
  obtain ⟨i,pi⟩ := act _ _ px hh
  obtain ⟨j,qj⟩ := act _ _ qx hh
  refine ⟨(edge_ne h.1 px).symm,(edge_ne h.1 qx).symm,?_,
    ⟨i,sole_child_support h hl pc pi⟩,⟨j,sole_child_support h hl qc qj⟩,
    Subset.antisymm (hybridCoverage h hl he) ?_⟩
  · rintro rfl
    simp [Hybrid,he] at hh
  intro k ak
  rcases mem_union.mp ak with ap|aq
  · exact parent_data h hl px k ap (sub ak)
  exact parent_data h hl qx k aq (sub ak)

end CharacterAnchors
