module

public import TreeThresholds.BinaryDefs
public import TreeThresholds.Clusters
public import TreeThresholds.Hierarchy

set_option autoImplicit false

@[expose] public section

namespace TreeThresholdsDraft.Proof
open Finset Relation

variable {X V : Type*} {G : Diagram X V} {u v w : V}

lemma common_end (ht : G.IsTree) (h : G.Reach u w) (k : G.Reach v w) :
    G.Reach u v ∨ G.Reach v u := by
  induction h with
  | refl => exact .inr k
  | @tail a b ha e ih =>
    rcases k.cases_tail with h'|⟨p,hp,ep⟩
    · exact .inl (h' ▸ ha.tail e)
    exact ih (ht.2 _ _ _ ep e ▸ hp)

variable [Fintype X] [DecidableEq X] {T : RankedTree X} {i : Input X}

lemma weak_eq {p q : Label X} {a b : Finset X} (hp : LeastCluster T p a) (hq : LeastCluster T q b) :
    WeakTree T p q ↔ a ⊆ b := by
  constructor
  · rintro ⟨u,v,hu,hv,huv⟩
    exact (hp.2.2 _ hu.1 hu.2.1).trans (huv.trans (hv.2.2 _ hq.1 hq.2.1))
  exact fun h => ⟨a,b,hp,hq,h⟩

variable [Fintype V]

noncomputable def toHierarchy (ht : G.IsTree) : RankedTree X where
  clusters := univ.image (cluster G)
  rank c := c.card - 1
  hasRoot := by
    obtain ⟨r,hr⟩ := ht.1
    exact mem_image.mpr ⟨r,mem_univ _,Subset.antisymm (subset_univ _)
      (fun _ _ => cluster_mem.mpr (hr _))⟩
  nonempty c hc := by
    obtain ⟨v,_,rfl⟩ := mem_image.mp hc
    obtain ⟨x,hx⟩ := has_descendant G v
    exact ⟨x,cluster_mem.mpr hx⟩
  singletonLeaf x := ⟨mem_image.mpr ⟨_,mem_univ _,cluster_leaf G x⟩,by simp⟩
  laminar a ha b hb := by
    obtain ⟨u,_,rfl⟩ := mem_image.mp ha
    obtain ⟨v,_,rfl⟩ := mem_image.mp hb
    by_cases h : Disjoint (cluster G u) (cluster G v)
    · exact .inr (.inr h)
    obtain ⟨x,hu,hv⟩ := not_disjoint_iff.mp h
    rcases common_end ht (cluster_mem.mp hu) (cluster_mem.mp hv) with uv|vu
    · exact .inr (.inl (cluster_sub uv))
    exact .inl (cluster_sub vu)
  rankStrictlyIncreases a ha b _ h := by
    obtain ⟨u,_,rfl⟩ := mem_image.mp ha
    obtain ⟨x,hx⟩ := has_descendant G u
    have := card_pos.mpr (show (cluster G u).Nonempty from ⟨x,cluster_mem.mpr hx⟩)
    have := card_lt_card h
    omega

lemma hierarchy_least {p : Label X} (ht : G.IsTree) (h : G.Least p v) :
    LeastCluster (toHierarchy ht) p (cluster G v) := by
  refine ⟨mem_image.mpr ⟨v,mem_univ _,rfl⟩,common_iff.mp h.1,?_⟩
  intro c hc sub
  obtain ⟨u,_,rfl⟩ := mem_image.mp hc
  exact cluster_sub (h.2 u (common_iff.mpr sub))

lemma hierarchy_of_tree (ht : G.IsTree) (r : G.Realizes i) :
    SatisfiesTree i (toHierarchy ht) := by
  obtain ⟨l,hl,t⟩ := r
  change Tests i (WeakTree (toHierarchy ht))
  refine tests_transfer ?_ t
  intro p q hp hq
  rw [weak_eq (hierarchy_least ht (hl p hp)) (hierarchy_least ht (hl q hq))]
  exact least_sub (hl _ hp)

end TreeThresholdsDraft.Proof
