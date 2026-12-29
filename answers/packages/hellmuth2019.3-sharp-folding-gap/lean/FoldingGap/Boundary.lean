module

public import FoldingGap.Region

@[expose] public section

noncomputable section
namespace FoldingGap
open Finset
open scoped Classical BigOperators

namespace Multi
variable {V S : Type} {N : Graph V S} {u v w z j : V}

theorem boundary_hybrid (ok : Multi N) (p : Boundary N v) : Hybrid N v := by
  obtain ⟨_,_,_,_,_,_,s,_,_,_,ne,_,e,g⟩ := p
  exact by_contra (fun m => g (s.uniform ok e m ne))

theorem boundary_together (ok : Multi N) (p : Boundary N u) (q : Boundary N v) :
    together N u v := by
  intro r a b
  let C := avoiding N r u
  let U := fun x => x ≠ r ∧ (C x ↔ ¬ C N.root)
  have zone : Region N r U := by
    refine ⟨fun h => by have d := h.2; tauto,fun h => h.1 rfl,?_⟩
    intro x y e l t
    have same : C x ↔ C y := ⟨fun s => s.tail ⟨l,t,.inl e⟩,fun s => s.tail ⟨t,l,.inr e⟩⟩
    exact and_congr (iff_of_true l t) (iff_congr same Iff.rfl)
  have equal := (zone.boundary ok p).trans (zone.boundary ok q).symm
  by_cases h : C N.root
  · by_contra ne
    have d : U v := ⟨b,iff_of_false ne (not_not.mpr h)⟩
    exact ((equal.mpr d).2.mp Relation.ReflTransGen.refl) h
  · have d : U u := ⟨a,iff_of_true Relation.ReflTransGen.refl h⟩
    exact (equal.mp d).2.mpr h

theorem pole [Fintype V] (ok : Multi N) (few : level N ≤ 1) :
    ∃ j, ∀ v, Boundary N v → v = j := by
  by_cases h : ∃ v, Boundary N v
  · obtain ⟨u,m⟩ := h
    refine ⟨u,fun v q => ?_⟩
    have block : commonBlock N {v,u} := by
      have all (x : V) (e : x ∈ ({v,u} : Finset V)) : Boundary N x := by
        rw [mem_insert,mem_singleton] at e
        rcases e with rfl|rfl
        · exact q
        · exact m
      exact ⟨fun x e => ok.boundary_hybrid (all x e),
        fun x e y f => ok.boundary_together (all x e) (all y f)⟩
    have bound : ({v,u} : Finset V).card ≤ level N :=
      le_sup (f := card) (mem_filter.mpr ⟨mem_univ _,block⟩)
    by_contra ne
    rw [card_pair ne] at bound
    omega
  · exact ⟨N.root,fun v p => (h ⟨v,p⟩).elim⟩

end Multi

end FoldingGap
