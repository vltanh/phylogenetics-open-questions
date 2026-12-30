module

public import SimpleTriplets.Cuts
import all SimpleTriplets.Defs

public section

namespace SimpleTriplets.Network
open Finset Relation

variable {N : Network} {S A B X U : Taxa} {x y : ℕ}

theorem endpoints (L : N.legal X) {e : ℕ × ℕ} (he : e ∈ N.arcs) :
    e.1 ∈ N.vertices ∧ e.2 ∈ N.vertices :=
  L.2.2.2.2.1 e he

theorem no_reverse (L : N.legal X) {u v : ℕ} (huv : (u,v) ∈ N.arcs) :
    (v,u) ∉ N.arcs := by
  obtain ⟨r,hr⟩ := L.2.2.2.2.2.1
  intro hvu
  exact lt_asymm (hr (u,v) huv) (hr (v,u) hvu)

theorem no_loop (L : N.legal X) {e : ℕ × ℕ} (h : e ∈ N.arcs) : e.1 ≠ e.2 := by
  obtain ⟨r,hr⟩ := L.2.2.2.2.2.1
  intro eq
  exact (ne_of_lt (hr e h)) (congrArg r eq)

theorem rim_degree (L : N.legal X) (v : ℕ) :
    (N.rim {v}).card = (parents N.arcs v).card + (children N.arcs v).card := by
  let I := N.arcs.filter fun e => e.2 = v
  let O := N.arcs.filter fun e => e.1 = v
  have dis : Disjoint I O := by
    intro T sub sub' e he
    obtain ⟨f,eq⟩ := mem_filter.mp (sub he)
    exact (no_loop L f ((mem_filter.mp (sub' he)).2.trans eq.symm)).elim
  have heq : N.rim {v} = I ∪ O := by
    ext e
    simp only [rim,crosses,I,O,mem_filter,mem_union,mem_singleton]
    have ne := fun h : e ∈ N.arcs => no_loop L h
    grind
  rw [heq,card_union_of_disjoint dis]
  unfold parents children
  congr 1
  · symm
    apply card_image_of_injOn
    intro a ha b hb eq
    exact Prod.ext eq ((mem_filter.mp ha).2.trans (mem_filter.mp hb).2.symm)
  · symm
    apply card_image_of_injOn
    intro a ha b hb eq
    exact Prod.ext ((mem_filter.mp ha).2.trans (mem_filter.mp hb).2.symm) eq

theorem degrees (L : N.legal X) (hn : 3 ≤ X.card) (hx : x ∈ N.vertices) :
    (N.rim {x}).card =
      if x = N.root then 2 else if x ∈ X.image N.leaf then 1 else 3 := by
  have h := L.2.2.2.2.2.2 x hx
  rw [rim_degree L]
  have nt : X.card ≠ 1 := by omega
  by_cases e : x = N.root
  · simp only [e,ite_true,nt,ite_false,Prod.mk.injEq] at h ⊢
    omega
  by_cases t : x ∈ X.image N.leaf
  · simp only [e,ite_true,t,ite_false,Prod.mk.injEq] at h ⊢
    omega
  · simp only [e,ite_false,t,Prod.mk.injEq] at h ⊢
    omega

theorem pair_cut (L : N.legal X) (x y : ℕ) : (N.between {x} {y}).card ≤ 1 := by
  rw [card_le_one]
  rintro ⟨u,v⟩ he ⟨w,z⟩ hf
  simp only [between,mem_filter,mem_singleton] at he hf
  have := no_reverse L he.1
  grind

end SimpleTriplets.Network
