module

public import MasnHardness.Network

set_option autoImplicit false

@[expose] public section

namespace MasnHardnessChallenge
noncomputable section
open Finset
open scoped Classical

variable {V W X Y α β : Type} [DecidableEq V] [DecidableEq W]
  [DecidableEq X] [DecidableEq Y]

variable {N : Network V α} {P : Network W β} {u v w : V} {a : α} {b : β}

open GraftVertex

lemma mount_ne (N : Network V α) (P : Network W β) :
    Function.Injective (mount N P) := by
  intro x y e
  unfold mount at e
  cases a : N.label x <;> cases b : N.label y <;> simp only [a,b] at e
  · exact outer.inj e
  · contradiction
  · contradiction
  · exact N.distinct_labels (a.trans (congrArg some (inner.inj e).1)) b

lemma mount_edge (P : Network W β) (h : Edge N u v) : mount N P u = .outer u := by
  simp [mount,edge_unmarked h]

lemma mount_leaf (P : Network W β) (h : N.label u = some a) :
    mount N P u = .inner a P.root := by simp [mount,h]

omit [DecidableEq W] in
lemma inner_inj (V : Type) (a : α) :
    Function.Injective (inner a : W → GraftVertex V W α) :=
  fun _ _ e => (inner.inj e).2

variable [DecidableEq α]

def gNodes (N : Network V α) (P : Network W β) :=
  (N.vertices.image (mount N P)) ∪
    ((Labels N).product P.vertices).image (fun s => GraftVertex.inner s.1 s.2)

def gArcs (N : Network V α) (P : Network W β) :=
  (N.arcs.image (fun e => (mount N P e.1, mount N P e.2))) ∪
    ((Labels N).product P.arcs).image
      (fun e => (GraftVertex.inner e.1 e.2.1, GraftVertex.inner e.1 e.2.2))

def gLabel (N : Network V α) (P : Network W β) : GraftVertex V W α → Option (α × β)
  | .outer _ => none
  | .inner a w => if a ∈ Labels N then (P.label w).map (fun b => (a,b)) else none

lemma g_mount_node (P : Network W β) (h : u ∈ N.vertices) :
    mount N P u ∈ gNodes N P := mem_union_left _ (mem_image_of_mem _ h)

lemma g_inner_node (ha : a ∈ Labels N) {x : W} (h : x ∈ P.vertices) :
    GraftVertex.inner a x ∈ gNodes N P :=
  mem_union_right _ (mem_image.mpr ⟨(a,x),mem_product.mpr ⟨ha,h⟩,rfl⟩)

lemma g_node {x : GraftVertex V W α} (h : x ∈ gNodes N P) :
    (∃ i ∈ N.vertices, mount N P i = x) ∨
    (∃ a ∈ Labels N, ∃ j ∈ P.vertices, GraftVertex.inner a j = x) := by
  rcases mem_union.mp h with g|g
  · exact Or.inl (mem_image.mp g)
  obtain ⟨⟨a,j⟩,t,rfl⟩ := mem_image.mp g
  exact Or.inr ⟨a,(mem_product.mp t).1,j,(mem_product.mp t).2,rfl⟩

lemma g_node_outer (h : outer v ∈ gNodes N P) : v ∈ N.vertices ∧ N.label v = none := by
  rcases g_node h with ⟨i,hi,e⟩|⟨_,_,_,_,e⟩
  · unfold mount at e
    cases b : N.label i <;> simp only [b] at e
    · have t := outer.inj e
      exact t ▸ ⟨hi,b⟩
    · contradiction
  · contradiction

lemma g_node_inner {x : W} (h : inner a x ∈ gNodes N P) : a ∈ Labels N ∧ x ∈ P.vertices := by
  rcases g_node h with ⟨i,hi,e⟩|⟨a',ha,j,hj,e⟩
  · unfold mount at e
    cases b : N.label i <;> simp only [b] at e
    · contradiction
    obtain ⟨rfl,rfl⟩ := inner.inj e
    exact ⟨label_in b, P.root_mem⟩
  · obtain ⟨rfl,rfl⟩ := inner.inj e
    exact ⟨ha,hj⟩

lemma g_mount_arc (P : Network W β) (h : Edge N u v) :
    (mount N P u,mount N P v) ∈ gArcs N P := mem_union_left _ (mem_image.mpr ⟨(u,v),h,rfl⟩)

lemma g_inner_arc (ha : a ∈ Labels N) {x y : W} (h : Edge P x y) :
    (inner a x,inner a y) ∈ gArcs N P :=
  mem_union_right _ (mem_image.mpr ⟨(a,x,y),mem_product.mpr ⟨ha,h⟩,rfl⟩)

lemma g_arc {x y : GraftVertex V W α} (h : (x,y) ∈ gArcs N P) :
    (∃ i j, Edge N i j ∧ x = .outer i ∧ y = mount N P j) ∨
    (∃ a ∈ Labels N, ∃ i j, Edge P i j ∧ x = .inner a i ∧ y = .inner a j) := by
  rcases mem_union.mp h with g|g
  · obtain ⟨⟨i,j⟩,a,e⟩ := mem_image.mp g
    exact Or.inl ⟨i,j,a,(congrArg Prod.fst e).symm.trans (mount_edge _ a),(congrArg Prod.snd e).symm⟩
  · obtain ⟨⟨a,i,j⟩,t,e⟩ := mem_image.mp g
    exact Or.inr ⟨a,(mem_product.mp t).1,i,j,(mem_product.mp t).2,
      (congrArg Prod.fst e).symm,(congrArg Prod.snd e).symm⟩

lemma g_src {x y : GraftVertex V W α} (h : (x,y) ∈ gArcs N P) :
    x ∈ gNodes N P ∧ y ∈ gNodes N P := by
  rcases g_arc h with ⟨i,j,e,rfl,rfl⟩|⟨a,ha,i,j,e,rfl,rfl⟩
  · rw [← mount_edge P e]
    exact ⟨g_mount_node _ (edge_src e),g_mount_node _ (edge_dst e)⟩
  · exact ⟨g_inner_node ha (edge_src e),g_inner_node ha (edge_dst e)⟩

end
end MasnHardnessChallenge
