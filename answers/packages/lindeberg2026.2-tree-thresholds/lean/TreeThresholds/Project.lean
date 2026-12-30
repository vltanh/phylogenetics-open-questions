module

public import TreeThresholds.CoverDefs
public import TreeThresholds.Expansion

set_option autoImplicit false

@[expose] public section

namespace TreeThresholdsDraft.Proof
open Finset Relation

variable {X : Type*} [DecidableEq X] {i : Input X} {p q : Label X} {μ : Profile X}

variable {k : ℕ} {s t : Finset X}

lemma nonempty_good (h : Good i μ k s) : s.Nonempty := by
  cases h with
  | grow _ _ ne _ _ _ _ _ => exact ne

lemma closed_good (h : Good i μ k s) : ClosedAt i μ s := by
  cases h with
  | grow _ _ _ cls _ _ _ _ => exact cls

lemma next_sets (h : Good i μ k s) :
    ∃ B : Finset (Finset X), B.card ≤ k ∧ (∀ t ∈ B, t ⊂ s) ∧ Fits i μ s B ∧
      ∀ t ∈ B, Good i μ k t := by
  cases h with
  | grow s B _ _ cap smaller cover sub => exact ⟨B,cap,smaller,cover,sub⟩

variable [Fintype X] {V : Type*} {G : Diagram X V} {v : V} {l : Label X → V}

omit [DecidableEq X] in
lemma cluster_nonempty (G : Diagram X V) (v : V) : (cluster G v).Nonempty := by
  obtain ⟨x,hx⟩ := has_descendant G v
  exact ⟨x,cluster_mem.mpr hx⟩

omit [DecidableEq X] in
lemma cluster_top (h : ∀ w, G.Reach v w) : cluster G v = univ := by
  ext x
  exact iff_of_true (cluster_mem.mpr (h _)) (mem_univ _)

lemma cluster_good (hl : ∀ p, Support i p → G.Least p (l p))
    (hb : G.DegreeBound k) (v : V) : Good i (fun p => cluster G (l p)) k (cluster G v) := by
  classical
  refine rank_induction G (fun u => Good i (fun p => cluster G (l p)) k (cluster G u)) ?_ v
  intro u ih
  by_cases he : ∃ w, G.edge u w ∧ cluster G w = cluster G u
  · obtain ⟨w,hw,h⟩ := he
    exact h ▸ ih w hw
  obtain ⟨B,cap,child⟩ := hb u
  refine .grow _ (B.image (cluster G)) (cluster_nonempty _ _) ?_ (card_image_le.trans cap) ?_ ?_ ?_
  · intro p hp sub
    exact cluster_sub ((hl _ hp).2 _ (common_iff.mpr sub))
  · intro t ht
    obtain ⟨w,hw,rfl⟩ := mem_image.mp ht
    have e := (child _).mpr hw
    exact Finset.ssubset_iff_subset_ne.mpr ⟨cluster_sub (.single e),fun eq => he ⟨w,e,eq⟩⟩
  · intro p hp sub hn
    obtain ⟨w,e,h⟩ := (diagram_local hl).cover u p hp sub (fun e => hn (congrArg (cluster G) e.symm))
    exact ⟨_,mem_image.mpr ⟨w,(child _).mp e,rfl⟩,h⟩
  · intro t ht
    obtain ⟨w,hw,rfl⟩ := mem_image.mp ht
    exact ih w ((child _).mpr hw)

/-- `thm:branch` Project a bounded network onto proper set covers. -/
theorem bounded_projection (i : Input X) (k : ℕ) (G : Diagram X V) (root : G.Rooted)
    (bound : G.DegreeBound k) (r : G.Realizes i) :
    ∃ μ, Admissible i μ ∧ Good i μ k univ := by
  obtain ⟨l,hl,t⟩ := r
  obtain ⟨v,hv⟩ := root
  exact ⟨_,diagram_profile hl t,cluster_top hv ▸ cluster_good hl bound v⟩

end TreeThresholdsDraft.Proof
