module

public import NearStack.ReduceIso
public import NearStack.MakeCut

set_option autoImplicit false

@[expose] public section

namespace NearStackProof
open NearStack Relation Finset

variable {N K : Network} {D : Finset ℤ} {a b c p q r g u v w x y z : ℤ}

theorem minimal_collision_has_no_shared_cherry (N M : Network) (h : Collision N M)
    (least : ∀ D E : Network, Collision D E → N.leaves.card ≤ D.leaves.card) :
    (∀ a b, ¬ N.Cherry a b ∧ ¬ M.Cherry a b) ∧
      (∀ a b, ¬ (N.ReticCherry a b ∧ M.ReticCherry a b)) := by
  obtain ⟨hN,hM,n,m,he,hs,bad⟩ := h
  constructor
  · intro a b
    have no : ¬ N.Cherry a b := restore_ordinary_collision ⟨hN,hM,n,m,he,hs,bad⟩ least
    exact ⟨no,fun j => no (cherry_transfer hM hN he.symm (fun x y z => (hs x y z).symm) j)⟩
  rintro a b ⟨⟨g,h⟩,⟨g',j⟩⟩
  obtain ⟨p,r,c,i,d⟩ := cut_fork hN n h
  obtain ⟨p',r',c',i',d'⟩ := cut_fork hM m j
  have k := Cut.trim hN n d
  have l := Cut.trim hM m d'
  have iso := reduced_iso hN hM he hs i.lb least d d' k l
  exact bad (restore_fork_visible hN hM i i' k l d d' iso (visible_match hN hM he hs h j))

end NearStackProof
