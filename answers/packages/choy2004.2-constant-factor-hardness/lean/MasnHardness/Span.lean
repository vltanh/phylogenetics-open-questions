module

public import MasnHardness.Shape
public import MasnHardness.Network

set_option autoImplicit false

@[expose] public section

namespace MasnHardnessChallenge
noncomputable section
open Finset
open scoped Classical

variable {V W α β : Type} [DecidableEq V] [DecidableEq W]
  {N : Network V α} {P : Network W β} {u v w : V}
  {A B C : Set V} {a b : α} {t l r : Form α}

lemma Span.mem (h : Span N A u t) : u ∈ A := by
  cases h <;> assumption

lemma Span.here (h : Span N A u t) : u ∈ N.vertices := by
  cases h with
  | tip _ e => exact lab_mem e
  | pass _ e _ | fork _ e _ _ _ _ _ _ => exact edge_src e

lemma Span.mono (h : Span N A u t) (hh : A ⊆ B) : Span N B u t := by
  induction h with
  | tip h e => exact .tip (hh h) e
  | pass h e _ ih => exact .pass (hh h) e (ih hh)
  | fork h e g i j d l r => exact .fork (hh h) e g (i.trans hh) (j.trans hh) d l r

lemma Span.anywhere (h : Span N A u t) : realizes N t := ⟨_,h.mono (Set.subset_univ _)⟩

lemma Span.localized (h : Span N A u t) (g : ∀ y ∈ A, Reach N u y → y ∈ B) :
    Span N B u t := by
  induction h generalizing B with
  | tip h e => exact .tip (g _ h .refl) e
  | pass h e _ ih =>
    exact .pass (g _ h .refl) e (ih (fun y hy z => g y hy (.head e z)))
  | @fork A u x y l r C D h e f i j d _ _ ih it =>
    exact .fork (g _ h .refl) e f (show C ∩ B ⊆ B from Set.inter_subset_right) (show D ∩ B ⊆ B from Set.inter_subset_right)
      (d.mono Set.inter_subset_left Set.inter_subset_left)
      (ih (fun z hz q => ⟨hz,g z (i hz) (.head e q)⟩))
      (it (fun z hz q => ⟨hz,g z (j hz) (.head f q)⟩))

lemma Span.without (h : Span N A v t) (e : Edge N u v) :
    Span N (A \ {u}) v t := by
  apply h.localized
  intro y hy g
  refine ⟨hy,?_⟩
  rintro rfl
  exact N.acyclic _ (edge_reach_strict e g)

lemma Span.prepend (h : Span N A v t) (hu : u ∈ A) (e : Edge N u v) : Span N A u t :=
  .pass hu e h

lemma Span.above (h : Span N Set.univ v t) (g : Reach N u v) : Span N Set.univ u t := by
  induction g with
  | refl => exact h
  | tail _ e ih => exact ih (.pass (Set.mem_univ _) e h)

lemma realizes.at_start (h : realizes N t) : Span N Set.univ N.root t := by
  obtain ⟨v,h⟩ := h
  exact h.above (N.rooted _ h.here)

variable [DecidableEq α]

lemma Span.leaf_in (h : Span N A u t) (ha : a ∈ t.tags) : ∃ v ∈ A, N.label v = some a := by
  induction h with
  | tip x e =>
    rw [Form.tags,mem_singleton] at ha
    exact ⟨_,x,e.trans (congrArg some ha.symm)⟩
  | pass _ _ _ ih => exact ih ha
  | fork _ _ _ i j _ _ _ ih it =>
    rw [Form.tags,mem_union] at ha
    rcases ha with g|g
    · obtain ⟨v,h,e⟩ := ih g
      exact ⟨v,i h,e⟩
    · obtain ⟨v,h,e⟩ := it g
      exact ⟨v,j h,e⟩

lemma realizes.tags (h : realizes N t) : t.tags ⊆ Labels N := by
  obtain ⟨u,h⟩ := h
  intro a ha
  obtain ⟨_,_,e⟩ := h.leaf_in ha
  exact label_in e

lemma Span.sound (h : Span N A u t) : t.sound := by
  induction h with
  | tip _ _ => exact trivial
  | pass _ _ _ ih => exact ih
  | fork _ _ _ _ _ d x y ih it =>
    refine ⟨ih,it,Finset.disjoint_left.mpr ?_⟩
    intro a g q
    obtain ⟨v,hv,h⟩ := x.leaf_in g
    obtain ⟨w,hw,k⟩ := y.leaf_in q
    obtain rfl := N.distinct_labels h k
    exact Set.disjoint_left.mp d hv hw

lemma Form.has_tag (t : Form α) : t.tags.Nonempty := by
  induction t with
  | leaf a => exact ⟨a,mem_singleton_self _⟩
  | fork _ _ ih _ => exact ih.mono (subset_union_left)

lemma Form.contains_self (t : Form α) : t ∈ t.nodes := by cases t <;> simp [Form.nodes]

lemma Form.desc (h : l ∈ t.nodes) : l.tags ⊆ t.tags ∧ l.size ≤ t.size := by
  induction t with
  | leaf a =>
    obtain rfl := mem_singleton.mp h
    exact ⟨Subset.rfl,le_rfl⟩
  | fork s t ih it =>
    rw [Form.nodes,mem_insert,mem_union] at h
    rcases h with rfl|h|h
    · exact ⟨Subset.rfl,le_rfl⟩
    · exact ⟨(ih h).1.trans subset_union_left, by rw [Form.size]; have := (ih h).2; omega⟩
    · exact ⟨(it h).1.trans subset_union_right, by rw [Form.size]; have := (it h).2; omega⟩

lemma Form.parts (h : Disjoint l.tags r.tags) : Disjoint l.nodes r.nodes := by
  apply Finset.disjoint_left.mpr
  intro x hx hy
  obtain ⟨a,ha⟩ := x.has_tag
  exact Finset.disjoint_left.mp h ((Form.desc hx).1 ha) ((Form.desc hy).1 ha)

lemma Form.left_out (l r : Form α) : .fork l r ∉ l.nodes := by
  intro h
  have e := (Form.desc h).2
  rw [Form.size] at e
  omega

lemma Form.right_out (l r : Form α) : .fork l r ∉ r.nodes := by
  intro h
  have e := (Form.desc h).2
  rw [Form.size] at e
  omega

end
end MasnHardnessChallenge
