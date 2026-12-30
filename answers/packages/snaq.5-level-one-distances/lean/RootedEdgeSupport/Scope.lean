module

public import RootedEdgeSupport.ScopeModel
public import RootedEdgeSupport.Radius
public import RootedEdgeSupport.Matching
import Mathlib.Data.Finset.Max

@[expose] public section

noncomputable section

namespace RootedEdgeSupport

universe u v w


namespace Net

open Finset

variable {A : Type u}


variable [DecidableEq A]

lemma visible {G : Graph A} {e : Token A} (he : e ∈ G) {x : Node A} (hx : x ∈ endpoints e.1) :
    x ∈ vertices G :=
  mem_biUnion.mpr ⟨e,he,Sym2.mem_toFinset.mpr hx⟩

theorem radius_exists {A : Type u} [DecidableEq A] (G : Graph A) (h : connected G) :
    ∃ r, covers G r := by
  let X := vertices G
  let f : Node A × Node A → ℕ := fun p => editDistance (under G) p.1 p.2
  refine ⟨(X.product X).sup f,?_⟩
  intro t ht u hu x hx
  have nonempty (z : Sym2 (Node A)) : ∃ y, y ∈ z := by
    induction z using Sym2.ind with
    | h a b => exact ⟨a,Sym2.mem_iff.mpr (Or.inl rfl)⟩
  obtain ⟨y,hy⟩ := nonempty (endpoints t.1)
  have y0 := visible ht hy
  have x0 := visible hu hx
  refine ⟨y,hy,f (y,x),le_sup (mem_product.mpr ⟨y0,x0⟩),?_⟩
  exact Nat.sInf_mem (s := {n | MovePath (under G) y x n}) (h y y0 x x0)

theorem full_match {A : Type u} [DecidableEq A] (G H : Graph A) (r : ℕ)
    (ne : G.Nonempty) (g : covers G r) (h : covers H r) :
    (∃ t ∈ G, ∃ u ∈ H, context r false G t = context r false H u) ↔
      topology G = topology H := by
  constructor
  · rintro ⟨t,ht,u,hu,e⟩
    obtain ⟨p,hp,_⟩ := (context_complete G H t u r (g _ ht) (h _ hu)).mp e
    exact (topology_criterion _ _).mpr ⟨p,hp⟩
  · intro eq
    obtain ⟨t,ht⟩ := ne
    obtain ⟨p,rfl⟩ := (topology_criterion _ _).mp eq
    exact ⟨t,ht,_,(mem_names p).mpr ht,(context_invariance G t p r false).symm⟩

theorem matching_order {A : Type u} [DecidableEq A] (G H : Graph A) (l r : ℕ)
    (le : l ≤ r) (s : Bool) : matched r s G H ≤ matched l s G H := by
  classical
  obtain ⟨P,g,opt⟩ := (matching_multiplicities G H (context r s G) (context r s H)).2
  unfold matched
  rw [←opt]
  exact (matching_multiplicities G H (context l s G) (context l s H)).1 P
    ⟨g.1,g.2.1,g.2.2.1, fun p hp => context_refines _ _ _ _ _ _ le s (g.2.2.2 p hp)⟩

end Net

end RootedEdgeSupport
