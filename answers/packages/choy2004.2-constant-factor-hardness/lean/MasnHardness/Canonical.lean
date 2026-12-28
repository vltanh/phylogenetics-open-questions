module

public import MasnHardness.Span

set_option autoImplicit false

@[expose] public section

namespace MasnHardnessChallenge
noncomputable section
open Finset
open scoped Classical

variable {V W α β : Type} [DecidableEq V] [DecidableEq W]
  {N : Network V α} {P : Network W β} {u v w : V}
  {A B C : Set V} {a b : α} {t l r : Form α}

lemma Child.smaller (h : Child t l) : l.size < t.size := by
  cases h <;> simp only [Form.size] <;> omega

variable [DecidableEq α]

lemma Child.isNode (h : Child t l) : l ∈ t.nodes := by
  cases h <;> simp [Form.nodes,Form.contains_self]

lemma Form.nodes_sub (h : l ∈ t.nodes) : l.nodes ⊆ t.nodes := by
  induction t with
  | leaf a =>
    obtain rfl := mem_singleton.mp h
    exact Subset.rfl
  | fork s t ih it =>
    rw [Form.nodes,mem_insert,mem_union] at h
    rcases h with rfl|h|h
    · exact Subset.rfl
    · exact (ih h).trans (subset_union_left.trans (subset_insert _ _))
    · exact (it h).trans (subset_union_right.trans (subset_insert _ _))

lemma Form.sound_of_mem (h : t.sound) (m : l ∈ t.nodes) : l.sound := by
  induction t with
  | leaf a =>
    obtain rfl := mem_singleton.mp m
    exact trivial
  | fork s t ih it =>
    rw [Form.nodes,mem_insert,mem_union] at m
    rcases m with rfl|m|m
    · exact h
    · exact ih h.1 m
    · exact it h.2.1 m

def arcsOf (t : Form α) := (t.nodes ×ˢ t.nodes).filter fun e => Child e.1 e.2

lemma arc_iff : (l,r) ∈ arcsOf t ↔ l ∈ t.nodes ∧ Child l r := by
  rw [arcsOf,mem_filter,mem_product]
  exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,Form.nodes_sub h.1 h.2.isNode⟩,h.2⟩⟩

lemma Form.go (m : l ∈ t.nodes) :
    Relation.ReflTransGen (fun x y => (x,y) ∈ arcsOf t) t l := by
  suffices ∀ s ∈ t.nodes, l ∈ Form.nodes s →
      Relation.ReflTransGen (fun x y => (x,y) ∈ arcsOf t) s l from
    this t t.contains_self m
  intro s hs
  induction s with
  | leaf a =>
    intro h
    obtain rfl := mem_singleton.mp h
    exact .refl
  | fork x y ih it =>
    rw [Form.nodes,mem_insert,mem_union]
    rintro (rfl|h|h)
    · exact .refl
    · exact .head (arc_iff.mpr ⟨hs,.left _ _⟩) (ih (Form.nodes_sub hs (Child.left _ _).isNode) h)
    · exact .head (arc_iff.mpr ⟨hs,.right _ _⟩) (it (Form.nodes_sub hs (Child.right _ _).isNode) h)

lemma Form.parent_exists (m : l ∈ t.nodes) (ne : l ≠ t) : ∃ s, (s,l) ∈ arcsOf t := by
  rcases (Form.go m).cases_tail with eq|⟨x,_,h⟩
  · contradiction
  · exact ⟨x,h⟩

lemma root_out (m : l ∈ t.nodes) (e : Child l r) : r ≠ t := by
  rintro rfl
  exact e.smaller.not_ge (Form.desc m).2

lemma Form.parent_unique {s : Form α} (h : t.sound)
    (e : (l,s) ∈ arcsOf t) (f : (r,s) ∈ arcsOf t) : l = r := by
  induction t with
  | leaf a =>
    exact (mem_singleton.mp (arc_iff.mp e).1).trans (mem_singleton.mp (arc_iff.mp f).1).symm
  | fork x y ih it =>
    obtain ⟨m,ce⟩ := arc_iff.mp e
    obtain ⟨n,cf⟩ := arc_iff.mp f
    rw [Form.nodes,mem_insert,mem_union] at m n
    have d := Form.parts h.2.2
    rcases m with rfl|m|m <;> rcases n with rfl|n|n
    · rfl
    · cases ce
      · exact (root_out n cf rfl).elim
      · exact (disjoint_left.mp d (Form.nodes_sub n cf.isNode) (Form.contains_self _)).elim
    · cases ce
      · exact (disjoint_left.mp d (Form.contains_self _) (Form.nodes_sub n cf.isNode)).elim
      · exact (root_out n cf rfl).elim
    · cases cf
      · exact (root_out m ce rfl).elim
      · exact (disjoint_left.mp d (Form.nodes_sub m ce.isNode) (Form.contains_self _)).elim
    · exact ih h.1 (arc_iff.mpr ⟨m,ce⟩) (arc_iff.mpr ⟨n,cf⟩)
    · exact (disjoint_left.mp d (Form.nodes_sub m ce.isNode) (Form.nodes_sub n cf.isNode)).elim
    · cases cf
      · exact (disjoint_left.mp d (Form.contains_self _) (Form.nodes_sub m ce.isNode)).elim
      · exact (root_out m ce rfl).elim
    · exact (disjoint_left.mp d (Form.nodes_sub n cf.isNode) (Form.nodes_sub m ce.isNode)).elim
    · exact it h.2.1 (arc_iff.mpr ⟨m,ce⟩) (arc_iff.mpr ⟨n,cf⟩)

lemma form_in (h : t.sound) (m : l ∈ t.nodes) (ne : l ≠ t) :
    (incoming (arcsOf t) l).card = 1 := by
  obtain ⟨x,e⟩ := Form.parent_exists m ne
  refine card_eq_one.mpr ⟨(x,l),?_⟩
  ext ⟨y,z⟩
  rw [mem_filter,mem_singleton]
  constructor
  · rintro ⟨f,hz⟩
    change z = l at hz
    subst z
    exact Prod.ext (Form.parent_unique h f e) rfl
  · rintro h
    rw [h]
    exact ⟨e,rfl⟩

lemma form_leaf (t : Form α) (a : α) : outgoing (arcsOf t) (.leaf a) = ∅ := by
  ext ⟨x,y⟩
  rw [mem_filter,arc_iff]
  simp only [notMem_empty,iff_false]
  rintro ⟨⟨_,h⟩,e⟩
  change x = .leaf a at e
  subst x
  cases h

lemma form_two (h : t.sound) (m : .fork l r ∈ t.nodes) :
    (outgoing (arcsOf t) (.fork l r)).card = 2 := by
  let s := Form.fork l r
  have ne : l ≠ r := fun e => disjoint_left.mp (Form.parts (Form.sound_of_mem h m).2.2)
    l.contains_self (e.symm ▸ r.contains_self)
  refine card_eq_two.mpr ⟨(s,l),(s,r),fun h => ne (Prod.mk.inj h).2,?_⟩
  ext ⟨x,y⟩
  rw [mem_filter,arc_iff,mem_insert,mem_singleton]
  constructor
  · rintro ⟨⟨_,h⟩,e⟩
    change x = .fork l r at e
    subst x
    cases h
    · exact Or.inl rfl
    · exact Or.inr rfl
  · rintro (g|g)
    · obtain ⟨rfl,rfl⟩ := Prod.mk.inj g
      exact ⟨⟨m,.left _ _⟩,rfl⟩
    · obtain ⟨rfl,rfl⟩ := Prod.mk.inj g
      exact ⟨⟨m,.right _ _⟩,rfl⟩

def canonical (t : Form α) (h : t.sound) : Network (Form α) α where
  vertices := t.nodes
  arcs := arcsOf t
  root := t
  label := fun s => if s ∈ t.nodes then s.head else none
  root_mem := t.contains_self
  arc_closed := fun e m => mem_product.mp (mem_filter.mp m).1
  acyclic := by
    intro s p
    have dec : ∀ {x y}, Relation.TransGen (fun i j => (i,j) ∈ arcsOf t) x y → y.size < x.size := by
      intro x y e
      induction e with
      | single h => exact (arc_iff.mp h).2.smaller
      | tail _ f ih => exact ((arc_iff.mp f).2.smaller).trans ih
    exact (dec p).false
  rooted := fun _ m => Form.go m
  root_indegree := by
    refine card_eq_zero.mpr (eq_empty_of_forall_notMem ?_)
    rintro ⟨x,y⟩ m
    obtain ⟨e,q⟩ := mem_filter.mp m
    exact root_out (arc_iff.mp e).1 (arc_iff.mp e).2 q
  bounded_indegree := by
    intro x m n
    rw [show _ = 1 from form_in h m n]
    decide
  bounded_outdegree := by
    intro x m
    cases x with
    | leaf a => exact (congrArg card (form_leaf t a)).trans_le (by simp)
    | fork l r => exact (form_two h m).le
  sink_iff := by
    intro x
    by_cases m : x ∈ t.nodes
    · rw [ite_eq_left m,and_iff_right m]
      cases x with
      | leaf a =>
        exact iff_of_true ⟨a,rfl⟩ (card_eq_zero.mpr (form_leaf t a))
      | fork l r =>
        exact iff_of_false (by simp [Form.head]) (by rw [form_two h m];decide)
    · simp [m]
  distinct_labels := by
    intro x y a u v
    have split : ∀ z : Form α, (if z ∈ t.nodes then z.head else none) = some a → z = .leaf a := by
      intro z e
      split at e
      · cases z with
        | leaf b => exact congrArg Form.leaf (Option.some.inj e)
        | fork l r => contradiction
      · contradiction
    exact (split x u).trans (split y v).symm

lemma canonical_tree (h : t.sound) : IsTree (canonical t h) := fun _ m ne => form_in h m ne

lemma canonical_reduced (h : t.sound) : IsReduced (canonical t h) := by
  intro x m _
  cases x with
  | leaf a => intro g; exact Nat.zero_ne_one ((card_eq_zero.mpr (form_leaf t a)).symm.trans g)
  | fork l r => intro g; exact (by decide : (2:ℕ) ≠ 1) ((form_two h m).symm.trans g)

lemma leaf_node : Form.leaf a ∈ t.nodes ↔ a ∈ t.tags := by
  induction t <;> simp_all only [Form.nodes,Form.tags,mem_singleton,Form.leaf.injEq,
    mem_insert,mem_union,reduceCtorEq,false_or]

lemma canonical_tag (h : t.sound) : (canonical t h).label l = some a ↔ l = .leaf a ∧ a ∈ t.tags := by
  change (if l ∈ t.nodes then l.head else none) = some a ↔ _
  cases l with
  | leaf b =>
    simp [leaf_node,Form.head]
    grind
  | fork l r => simp [Form.head]

lemma canonical_labels (h : t.sound) : Labels (canonical t h) = t.tags := by
  ext a
  simp [labels_iff,canonical_tag]

end
end MasnHardnessChallenge
