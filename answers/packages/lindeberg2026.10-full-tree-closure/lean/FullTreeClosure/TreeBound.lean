module

public import FullTreeClosure.Layout

set_option autoImplicit false

@[expose] public section

namespace FullTreeClosureDraft.Proof
open Finset Relation

variable {X : Type*} [Fintype X] [DecidableEq X]
variable {H : Hierarchy X} {x y : X} {p q : Label X} {s t : Finset X}


lemma nested (hs : s ∈ H.clusters) (ht : t ∈ H.clusters) (a : x ∈ s) (b : x ∈ t) :
    s ⊆ t ∨ t ⊆ s :=
  (H.laminar _ hs _ ht).imp_right (fun h => h.resolve_right (fun k => disjoint_left.mp k a b))

lemma cluster_min (H : Hierarchy X) (s : Finset X) (h : s.Nonempty)
    (R : Finset X → Prop) (K : R univ) :
    ∃ t ∈ H.clusters, s ⊆ t ∧ R t ∧ ∀ z ∈ H.clusters, s ⊆ z → R z → t ⊆ z := by
  classical
  let F := H.clusters.filter fun t => s ⊆ t ∧ R t
  obtain ⟨t,ht,k⟩ := exists_min_image F card
    ⟨univ,mem_filter.mpr ⟨H.hasTop,subset_univ _,K⟩⟩
  obtain ⟨f,a,r⟩ := mem_filter.mp ht
  refine ⟨t,f,a,r,?_⟩
  intro z g b j
  obtain ⟨x,hx⟩ := h
  rcases nested f g (a hx) (b hx) with u|u
  · exact u
  exact (eq_of_subset_of_card_le u (k z (mem_filter.mpr ⟨g,b,j⟩))).symm.subset

lemma cluster_exists (H : Hierarchy X) (p : Label X) :
    ∃ t, LeastCluster H.clusters p t := by
  obtain ⟨t,f,a,_,k⟩ := cluster_min H p.val (has_point p) (fun _ => True) trivial
  exact ⟨t,f,a,fun z g b => k z g b trivial⟩

noncomputable def family (H : Hierarchy X) : Layout H.clusters where
  span p := Classical.choose (cluster_exists H p)
  sing := H.hasSingleton
  law p := Classical.choose_spec (cluster_exists H p)

noncomputable abbrev lca (H : Hierarchy X) := (family H).span

def wide (H : Hierarchy X) : Finset (Label X) :=
  (pairs X).filter fun q => q.val ∉ H.clusters

lemma mem_wide : q ∈ wide H ↔ q.val.card = 2 ∧ q.val ∉ H.clusters := by
  simp [wide,pairs]

lemma wide_of_nonmember (k : q.val ∉ H.clusters) : q ∈ wide H := by
  refine mem_wide.mpr ⟨(size_label q).resolve_left ?_,k⟩
  intro s
  obtain ⟨x,e⟩ := card_eq_one.mp s
  exact k (e.symm ▸ H.hasSingleton x)

lemma law (H : Hierarchy X) (q : Label X) : LeastCluster H.clusters q (lca H q) :=
  (family H).law q

lemma is_wide (k : q ∈ wide H) : q.val ⊂ lca H q :=
  Finset.ssubset_iff_subset_ne.mpr ⟨(law H q).2.1,fun e =>
    (mem_wide.mp k).2 (e.symm ▸ (law H q).1)⟩

lemma wide_size (k : q ∈ wide H) : 2 < (lca H q).card := by
  rw [←(mem_wide.mp k).1]
  exact card_lt_card (is_wide k)

lemma budget_card (k : Fintype.card X ≠ 2) (H : Hierarchy X) :
    Budget H = (wide H).card := by
  let B := H.clusters.filter fun c => c.card = 2
  let U := powersetCard 2 (univ : Finset X)
  have sub : B ⊆ U := fun _ h => mem_powersetCard.mpr ⟨subset_univ _,(mem_filter.mp h).2⟩
  have eq : (wide H).image Subtype.val = U \ B := by
    ext s
    constructor
    · intro h
      obtain ⟨p,a,rfl⟩ := mem_image.mp h
      obtain ⟨e,f⟩ := mem_wide.mp a
      exact mem_sdiff.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _,e⟩,
        fun t => f (mem_filter.mp t).1⟩
    intro h
    obtain ⟨a,b⟩ := mem_sdiff.mp h
    have e := (mem_powersetCard.mp a).2
    exact mem_image.mpr ⟨⟨s,by omega⟩,mem_wide.mpr ⟨e,fun t => b (mem_filter.mpr ⟨t,e⟩)⟩,rfl⟩
  rw [Budget,ite_eq_right k,←card_image_of_injective (wide H) Subtype.val_injective,eq,
    card_sdiff_of_subset sub]
  unfold U B
  rw [card_powersetCard,card_univ]

def both (n : Fintype.card X = 2) : Label X :=
  ⟨univ,by rw [card_univ,n]; exact ⟨by decide,le_rfl⟩⟩

omit [DecidableEq X] in
lemma both_size (n : Fintype.card X = 2) : (both n).val.card = 2 := card_univ.trans n

/-- `lem:lower` A proper pair outside the hierarchy requires an incoming comparison. -/
theorem wide_label_requires_nontrivial_incoming
    (h : Hierarchy X) (arcs : Finset (Comparison X)) (q : Label X)
    (hc : SameClosure h.clusters arcs) (hq : q.val.card = 2)
    (hwide : q.val ∉ h.clusters) :
    ∃ p, p ≠ q ∧ Raw arcs p q := by
  exact wide_incoming ((family h).same_iff.mp hc) ((family h).true_label q)
    (is_wide (mem_wide.mpr ⟨hq,hwide⟩)).2

/-- `lem:lower` Equality follows from support and all predecessor masks. -/
theorem closure_from_full_masks
    (h : Hierarchy X) (arcs : Finset (Comparison X))
    (hr : ∀ p q, Raw arcs p q → Full h.clusters p q)
    (hs : ∀ p, Supported arcs p)
    (hm : ∀ q c, LeastCluster h.clusters q c →
      ∀ x ∈ c, Seen (Plus arcs) x q) :
    SameClosure h.clusters arcs := by
  rw [(family h).full_eq] at hr
  exact (family h).same_iff.mpr ((family h).same hr hs fun q => hm q _ (law _ _))

/-- `thm:tree` Each wide pair requires its own comparison. -/
theorem full_tree_generator_lower_bound
    (h : Hierarchy X) (arcs : Finset (Comparison X))
    (hc : SameClosure h.clusters arcs) :
    Budget h ≤ arcs.card := by
  by_cases n : Fintype.card X = 2
  · rw [Budget,ite_eq_left n]
    apply card_pos.mpr
    rcases support_pair ((family h).incident hc (both n)) (both_size n) with ⟨_,e⟩|⟨_,e⟩ <;>
      exact ⟨_,e⟩
  rw [budget_card n]
  suffices t : wide h ⊆ arcs.image Prod.snd from (card_le_card t).trans card_image_le
  intro q hq
  obtain ⟨a,b⟩ := mem_wide.mp hq
  obtain ⟨_,_,e⟩ := wide_label_requires_nontrivial_incoming h arcs q hc a b
  exact mem_image_of_mem _ e

end FullTreeClosureDraft.Proof
