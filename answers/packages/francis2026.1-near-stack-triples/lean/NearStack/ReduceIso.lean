module

public import NearStack.ReduceNormal
public import NearStack.Restrict
public import NearStack.MakeCutCherry
public import NearStack.Restore

set_option autoImplicit false

@[expose] public section

namespace NearStackProof
open NearStack Relation Finset

variable {N K : Network} {D : Finset ℤ} {a b c p q r g u v w x y z : ℤ}

variable {M L : Network} {E : Finset ℤ}

lemma visible_match (hN : N.Normal) (hM : M.Normal) (he : N.leaves = M.leaves)
    (hs : SameTriples N M) (h : N.OtherParent a b g) (j : M.OtherParent a b p) :
    N.visible g = M.visible p := by
  apply (weak_candidate_unique M hM a b p j (N.visible g)).mp
  have w := (weak_candidate_unique N hN a b g h (N.visible g)).mpr rfl
  unfold WeakCandidate at w ⊢
  unfold SameTriples at hs
  simpa only [he,hs] using w

lemma reduced_iso (hN : N.Normal) (hM : M.Normal) (he : N.leaves = M.leaves)
    (hs : SameTriples N M) (hb : b ∈ N.leaves)
    (least : ∀ D E : Network, Collision D E → N.leaves.card ≤ D.leaves.card)
    (c : Cut N D b) (d : Cut M E b) (k : Trim N K D b) (l : Trim M L E b) :
    K.Isomorphic L := by
  by_contra bad
  have eq : K.leaves = L.leaves := by rw [k.leaves,l.leaves,he]
  have same : SameTriples K L := by
    intro x y z
    rw [trim_triples hN c k,trim_triples hM d l,hs]
  have less := least K L ⟨k.normal,l.normal,k.siblings,l.siblings,eq,same,bad⟩
  rw [k.leaves] at less
  exact (card_erase_lt_of_mem hb).not_ge less

lemma restore_ordinary_collision (h : Collision N M)
    (least : ∀ D E : Network, Collision D E → N.leaves.card ≤ D.leaves.card)
    (j : N.Cherry a b) : False := by
  obtain ⟨hN,hM,n,m,he,hs,hn⟩ := h
  have j' := cherry_transfer hN hM he hs j
  apply hn
  by_cases hbig : 2 < N.leaves.card
  · obtain ⟨p,i,c⟩ := cut_cherry hN j hbig
    obtain ⟨q,i',d⟩ := cut_cherry hM j' (by rwa [← he])
    have k := Cut.trim hN n c
    have l := Cut.trim hM m d
    exact restore_cherry hN hM i i' k l (reduced_iso hN hM he hs i.lb least c d k l)
  exact tiny_cherry_iso hN hM j j' he (le_of_not_gt hbig)

end NearStackProof
