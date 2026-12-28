module

public import BlockCover.Extract

set_option autoImplicit false

@[expose] public section

namespace BlockCover
open Finset Relation

noncomputable section
open scoped Classical
open Network
namespace Shape

variable {B H : Network} {X Y : Shape} {L : List Shape} {S : List Pair} {x : ℕ}

structure Sockets (B : Network) (L : List Shape) : Prop where
  binary : B.Binary
  clean (X : Shape) : X ∈ L → X.graph.Binary
  links (X : Shape) : X ∈ L → B.Link X.root X.graph
  separate : L.Pairwise (fun X Y => Disjoint X.graph.nodes Y.graph.nodes)

def expand (B : Network) : List Shape → Network
  | [] => B
  | X::L => (expand B L).fill X.root X.graph

lemma Sockets.tail (h : Sockets B (X::L)) : Sockets B L :=
  ⟨h.binary,fun _ m => h.clean _ (List.mem_cons_of_mem _ m),
    fun _ m => h.links _ (List.mem_cons_of_mem _ m),(List.pairwise_cons.mp h.separate).2⟩

lemma Sockets.well (h : Sockets B L) :
    (expand B L).Binary ∧
    ∀ H : Network, B.Link H.root H → (∀ Y ∈ L, Disjoint H.nodes Y.graph.nodes) →
    (expand B L).Link H.root H := by
  induction L with
  | nil => exact ⟨h.binary,fun _ e _ => e⟩
  | cons X L ih =>
    obtain ⟨b,a⟩ := ih h.tail
    have l : (expand B L).Link X.root X.graph := a _ (h.links X (by simp)) (List.pairwise_cons.mp h.separate).1
    rw [expand]
    refine ⟨l.binary b (h.clean X (by simp)),?_⟩
    intro H u d
    have t := a _ u (fun Y m => d _ (List.mem_cons_of_mem _ m))
    have f := d X (by simp)
    have n : H.root ≠ X.root :=
      ne_of_mem_of_not_mem (root_mem H) (disjoint_right.mp f (root_mem X.graph))
    refine ⟨l.next_leaf n t.hole,?_⟩
    intro v e k
    rw [l.nodes,mem_union] at e
    exact t.apart _ (mem_erase.mp (e.resolve_right (disjoint_left.mp f k))).2 k

lemma Sockets.first (h : Sockets B (X::L)) :
    (expand B L).Link X.root X.graph :=
  h.tail.well.2 _ (h.links X (by simp)) (List.pairwise_cons.mp h.separate).1

lemma Sockets.swapped (h : Sockets B (X::L)) (m : x ∈ X.graph.nodes) :
    Sockets (B.ren (Equiv.swap X.root x)) L := by
  let σ := Equiv.swap X.root x
  have fix {Y} (e : Y ∈ L) {a} (u : a ∈ Y.graph.nodes) : σ a = a :=
    let d := disjoint_right.mp ((List.pairwise_cons.mp h.separate).1 Y e) u
    Equiv.swap_apply_of_ne_of_ne (ne_of_mem_of_not_mem (root_mem X.graph) d).symm
      (ne_of_mem_of_not_mem m d).symm
  refine ⟨h.binary.ren _,h.tail.clean,?_,h.tail.separate⟩
  intro Y e
  have l := h.tail.links Y e
  have r : σ Y.root = Y.root := fix e (root_mem Y.graph)
  refine ⟨by simpa only [r] using (ren_leaf σ).mpr l.hole,?_⟩
  intro a k u
  exact l.apart _ ((ren_node σ).mp (by rw [fix e u];exact k)) u

lemma expand_rename (σ : Perm) (fix : ∀ Y ∈ L, ∀ a ∈ Y.graph.nodes, σ a = a) :
    (expand B L).ren σ = expand (B.ren σ) L := by
  induction L with
  | nil => rfl
  | cons X L ih =>
    have f := fix X (by simp)
    have g : X.graph.arcs.image (act σ) = X.graph.arcs := by
      conv => rhs; rw [← image_id (s := X.graph.arcs)]
      apply image_congr
      intro p hp
      have e : X.graph.E p.1 p.2 := hp
      exact Prod.ext (f _ e.left) (f _ e.right)
    rw [expand,expand]
    change (((expand B L).fill X.graph.root X.graph).ren σ) =
      (expand (B.ren σ) L).fill X.graph.root X.graph
    rw [fill_self_root,fill_self_root,← ih (fun Y e => fix _ (List.mem_cons_of_mem _ e))]
    simp [ren,image_union,g]

end Shape
end
end BlockCover
