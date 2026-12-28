module

public import AnchoredHybrids.Force

set_option autoImplicit false

@[expose] public section

namespace AnchoredHybridsDraft

open Finset Relation

namespace Proof

variable {U V : Type*} [PartialOrder U] [Fintype V] [DecidableEq V]

open scoped Classical

noncomputable def diagram (e : U ≃ V) : DAG V := by
  let arcs := univ.filter fun p : V × V => e.symm p.1 ⋖ e.symm p.2
  have inc {a b : V} (h : TransGen (fun x y => (x,y) ∈ arcs) a b) :
      e.symm a < e.symm b := by
    induction h with
    | single f => exact (mem_filter.mp f).2.1
    | tail _ f ih => exact lt_trans ih (mem_filter.mp f).2.1
  exact ⟨arcs,fun _ t => lt_irrefl _ (inc t)⟩

variable {e : U ≃ V} {a b c : U}

@[simp] lemma diagram_edge :
    Edge (diagram e) (e a) (e b) ↔ a ⋖ b := by
  simp [Edge,diagram]

@[simp] lemma diagram_path [Finite U] :
    Descends (diagram e) (e a) (e b) ↔ a ≤ b := by
  let : LocallyFiniteOrder U := LocallyFiniteOrder.ofFiniteIcc (fun _ _ => Set.toFinite _)
  constructor
  · intro t
    have h : ∀ x y, Edge (diagram e) x y → e.symm x ⋖ e.symm y := by
      intro x y f
      exact (mem_filter.mp f).2
    have ht : ReflTransGen (· ⋖ ·) (e.symm (e a)) (e.symm (e b)) :=
      ReflTransGen.lift e.symm h _ _ t
    simpa only [Equiv.symm_apply_apply] using le_iff_reflTransGen_covBy.mpr ht
  exact fun p => ReflTransGen.lift (r:=(· ⋖ ·)) (p:=Edge (diagram e)) e
    (fun _ _ h => diagram_edge.mpr h) _ _ (le_iff_reflTransGen_covBy.mp p)

lemma diagram_leaf [Finite U] :
    Leaf (diagram e) (e a) ↔ ∀ b, a ≤ b → b = a := by
  constructor
  · exact fun h b p => (e.injective (leaf_end h (diagram_path.mpr p))).symm
  rintro h x f
  obtain ⟨b,rfl⟩ := e.surjective x
  exact (diagram_edge.mp f).lt.ne (h b (diagram_edge.mp f).le).symm

lemma diagram_lca [Finite U] (ha : c ≤ a) (hb : c ≤ b)
    (h : ∀ u, u ≤ a → u ≤ b → u ≤ c) :
    IsLCA (diagram e) (e a) (e b) (e c) := by
  refine ⟨diagram_path.mpr ha,diagram_path.mpr hb,?_⟩
  intro x hx hy
  obtain ⟨u,rfl⟩ := e.surjective x
  exact diagram_path.mpr (h u (diagram_path.mp hx) (diagram_path.mp hy))

lemma diagram_nonhybrid (h : ∀ b c, b ⋖ a → c ⋖ a → b ≤ c ∨ c ≤ b) :
    ¬ Hybrid (diagram e) (e a) := by
  intro k
  obtain ⟨x,y,ex,ey,ne⟩ := hybrid_edge_iff.mp k
  obtain ⟨b,rfl⟩ := e.surjective x
  obtain ⟨c,rfl⟩ := e.surjective y
  have bn := fun he : b = c => ne (congrArg e he)
  have hb := diagram_edge.mp ex
  have hc := diagram_edge.mp ey
  rcases h b c hb hc with hbc | hcb
  · exact hb.2 (hbc.lt_of_ne bn) hc.lt
  exact hc.2 (hcb.lt_of_ne (Ne.symm bn)) hb.lt

end Proof

end AnchoredHybridsDraft
