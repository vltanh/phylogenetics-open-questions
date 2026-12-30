module

public import CuttableEncoding.TransferDefs
public import CuttableEncoding.Balance

set_option autoImplicit false

@[expose] public section

namespace CuttableEncodingProof

open CuttableEncoding

namespace Probe

open SimpleGraph Kernel
open Classical

variable {V W I : Type} {K : Kernel V I} {J : Kernel W I} {o : I → Prop}

def touches (K : Kernel V I) (C : K.rest.ConnectedComponent) : Set I :=
  {i | ∃ b, K.rest.connectedComponentMk (K.pin i b) = C}

variable [Fintype V] [Fintype W] [Fintype I]

omit [Fintype I] in
lemma detected (x : V) (i : I) :
    i ∈ touches K (K.rest.connectedComponentMk x) ↔ ∃ n, 0 < arrival K x i n := by
  constructor
  · rintro ⟨b,h⟩
    have p := (ConnectedComponent.exact h).symm
    refine ⟨_,Finset.sum_pos_iff_of_nonneg (fun _ _ => Nat.zero_le _) |>.mpr
      ⟨K.pin i b,Finset.mem_univ _,Nat.mul_pos (pos_dist _ _ p) ?_⟩⟩
    cases b <;> simp [edge,whole,link]
  rintro ⟨n,h⟩
  obtain ⟨y,_,hy⟩ := (Finset.sum_pos_iff_of_nonneg (fun _ _ => Nat.zero_le _)).mp h
  have g : K.whole.Adj (.inl y) (.inr i) := by
    by_contra ne
    simp [edge,ne] at hy
  have pos : 0 < count K.rest x y n :=
    Nat.pos_of_ne_zero (fun h => by simp [h] at hy)
  obtain ⟨p,_⟩ := (count_pos _ _ _).mp pos
  have e := ConnectedComponent.eq.mpr (show K.rest.Reachable y x from ⟨p.reverse⟩)
  rcases (show y = K.pin i false ∨ y = K.pin i true from g) with rfl|rfl
  · exact ⟨false,e⟩
  exact ⟨true,e⟩

lemma contacts_eq (d : K.Reads J o) {x : V} {y : W} (h : Row K J x y) :
    touches K (K.rest.connectedComponentMk x) = touches J (J.rest.connectedComponentMk y) := by
  ext i
  rw [detected,detected]
  simp_rw [same_hit (basis d) h]

lemma pinned_eq (d : K.Reads J o) {i j : I} {c : Bool} (h : Cert K J o i j c)
    (a b : Bool) :
    K.rest.connectedComponentMk (K.pin i (Flip c a)) =
      K.rest.connectedComponentMk (K.pin i (Flip c b)) →
    J.rest.connectedComponentMk (J.pin i a) = J.rest.connectedComponentMk (J.pin i b) := by
  obtain ⟨e,f,g,hi,hj,_,_,ord,_⟩ := d i j i j
  have rows := h.any (f i) (fun hn => h.stamp hn e f g hi hj ord)
  have countEq (r t : Bool) := count_dist (same_killed (basis d) (rows r) (rows t)
    (match_pair g hi hi r t))
  rw [ConnectedComponent.eq,ConnectedComponent.eq,← edist_ne_top_iff_reachable,
    ← edist_ne_top_iff_reachable,countEq]
  cases c <;> cases f i <;> cases a <;> cases b <;> simp [Flip,edist_comm]

end Probe

end CuttableEncodingProof
