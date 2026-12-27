module

public import NearStack.RestoreDefs

set_option autoImplicit false

@[expose] public section

namespace NearStackProof

open NearStack Finset Relation

namespace Restore

variable {N M D E : Network} {f F : ℤ → ℤ} {a b c p q r g u v : ℤ}

lemma extend {s t : Finset ℤ} (h : Set.BijOn f ↑s ↑t)
    (ha : a ∉ s) (hb : b ∉ t) :
    ∃ F : ℤ → ℤ, Set.BijOn F ↑(insert a s) ↑(insert b t) ∧
      (∀ x ∈ s, F x = f x) ∧ F a = b := by
  let F := Function.update f a b
  have keep (x : ℤ) (hx : x ∈ s) : F x = f x :=
    Function.update_of_ne (show x ≠ a from fun e => ha (e ▸ hx)) _ _
  have fresh : F a = b := Function.update_self ..
  have h' : Set.BijOn F ↑s ↑t := h.congr (fun x hx => (keep x hx).symm)
  refine ⟨F,?_,keep,fresh⟩
  rw [coe_insert,coe_insert,← fresh]
  exact h'.insert (by rw [fresh]; exact hb)

lemma inside (hD : D.nodes ⊆ N.nodes) (hF : Set.BijOn F ↑N.nodes ↑M.nodes)
    (hk : Set.BijOn F ↑D.nodes ↑E.nodes) (hu : u ∈ N.nodes) :
    F u ∈ E.nodes ↔ u ∈ D.nodes := by
  refine ⟨?_,fun hx => hk.mapsTo hx⟩
  intro hx
  obtain ⟨x,hx',he⟩ := hk.surjOn hx
  have h' := hF.injOn (hD hx') hu he
  exact h' ▸ (show x ∈ D.nodes from hx')

lemma rel_iff (hD : D.nodes ⊆ N.nodes) (hF : Set.BijOn F ↑N.nodes ↑M.nodes)
    (hf : Set.BijOn f ↑D.nodes ↑E.nodes) (keep : ∀ x ∈ D.nodes, F x = f x)
    (his : ∀ x ∈ D.nodes, ∀ y ∈ D.nodes, rel D.arcs x y ↔ rel E.arcs (f x) (f y))
    (hu : u ∈ N.nodes) (hv : v ∈ N.nodes) :
    rel E.arcs (F u) (F v) ↔ rel D.arcs u v := by
  have hk : Set.BijOn F ↑D.nodes ↑E.nodes := hf.congr (fun x hx => (keep x hx).symm)
  constructor
  · intro h
    have dx := (inside hD hF hk hu).mp (tail_node h)
    have dy := (inside hD hF hk hv).mp (head_node h)
    rw [keep u dx,keep v dy] at h
    exact (his u dx v dy).mpr h
  intro h
  have dx := tail_node h
  have dy := head_node h
  rw [keep u dx,keep v dy]
  exact (his u dx v dy).mp h

lemma leaf_fixed {S : Finset ℤ} (hk : Trim N D S b) (hb : F b = b)
    (fix : ∀ x ∈ D.leaves, f x = x) (keep : ∀ x ∈ D.nodes, F x = f x) :
    ∀ x ∈ N.leaves, F x = x := by
  intro x hx
  rcases eq_or_ne x b with rfl|h
  · exact hb
  have hm : x ∈ D.leaves := hk.leaves.symm ▸ mem_erase.mpr ⟨h,hx⟩
  exact (keep x (mem_filter.mp hm).1).trans (fix x hm)

lemma marked (hF : Set.BijOn F ↑N.nodes ↑M.nodes)
    (hu : u ∈ N.nodes) (hv : v ∈ N.nodes) (he : F v = q) : F u = q ↔ u = v := by
  rw [← he]
  exact hF.injOn.eq_iff hu hv

end Restore
end NearStackProof
