module

public import FullTreeClosure.TreeDefs
public import FullTreeClosure.Shallow

set_option autoImplicit false

@[expose] public section

namespace FullTreeClosureDraft.Proof
open Finset Relation

variable {X V : Type*} [Fintype X] [DecidableEq X] {G : Diagram X V}
    {u v w : V} {p q : Label X} {x : X} {s : Finset X}

omit [DecidableEq X] in
lemma below_mem : x ∈ G.below v ↔ G.Reach v (G.leaf x) := by
  classical
  simp [Diagram.below]

omit [DecidableEq X] in
lemma leaf_below (G : Diagram X V) (x : X) : G.below (G.leaf x) = {x} := by
  ext y
  rw [below_mem,mem_singleton]
  exact ⟨fun k => (leaf_point k).symm,by rintro rfl;exact .refl⟩

lemma mask_mem {F : OrderOf X} : x ∈ maskOf F p ↔ F (diagonal x) p := by
  classical
  simp [maskOf]

lemma mask_least (h : G.Least p v) : maskOf G.full p = G.below v := by
  ext x
  rw [mask_mem,below_mem]
  exact ⟨fun e => below_ancestor e h x (mem_singleton_self _),
    fun e => ⟨_,_,leaf_least G _,h,e⟩⟩

lemma coherent (G : Diagram X V) : Coherent G.full := by
  refine ⟨fun x => ⟨_,_,leaf_least G x,leaf_least G x,.refl⟩,
    fun x => (mask_least (leaf_least G x)).trans (leaf_below G x),?_,?_⟩
  · intro p q
    constructor
    · rintro ⟨u,v,a,b,t⟩
      rw [mask_least b]
      exact ⟨⟨_,_,a,a,.refl⟩,⟨_,_,b,b,.refl⟩,fun _ j => below_mem.mpr (t.trans (a.1 _ j))⟩
    rintro ⟨⟨_,_,a,_⟩,⟨_,v,_,b,_⟩,t⟩
    rw [mask_least b] at t
    exact ⟨_,_,a,b,a.2 _ (fun _ j => below_mem.mp (t j))⟩
  intro p q g _ k
  exact mask_mem.mpr (full_transitive (mask_mem.mp k) g)

noncomputable def readProfile {F : OrderOf X} (h : Coherent F) : Profile X where
  used p := F p p
  span := maskOf F
  leaves := h.1
  fixed := h.2.1
  ends p k := ((h.2.2.1 p p).mp k).2.2
  closed p q a b k := h.2.2.2 _ _ ((h.2.2.1 p q).mpr ⟨a,b,k⟩)

/-- `lem:semantic` A direct recognition criterion reads only the relation matrix. -/
theorem network_recognition [Nonempty X] (F : OrderOf X) :
    NetworkOrder F ↔ Coherent F := by
  constructor
  · rintro ⟨_,_,G,_,_,rfl⟩
    exact coherent G
  intro h
  have e : F = (readProfile h).rel := funext fun a => funext fun b =>
    propext (h.2.2.1 a b)
  rw [e]
  exact profile_network _

end FullTreeClosureDraft.Proof
