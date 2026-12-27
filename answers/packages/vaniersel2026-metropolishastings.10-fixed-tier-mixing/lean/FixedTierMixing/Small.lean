module

public import FixedTierMixing.NetworkDefs
public import FixedTierMixing.Placing

set_option autoImplicit false

@[expose] public section

namespace FixedTierMixing.Proof

open Finset
open scoped Classical

/-- `lem:small` -/
theorem short_staging {V T : Type*} [Fintype V] [Fintype T]
    (N : V → Finset V) (n r L : ℕ) (g : MoveGraph N (choices n r))
    (small : n ≤ 8*r^2) (J : T → V) (route : Routes N J L) :
    Staging N n r L univ (univ.image J) := by
  let stage (i) := univ.filter (fun x => ∃ t, Reach N univ (L-i) x (J t))
  have cap : choices n r ≤ incidenceCap r := small_ratio n r small
  refine ⟨stage,?_,?_,?_⟩
  · exact filter_true_of_mem (fun x _ => route x)
  · intro x hx
    obtain ⟨t,w⟩ := (mem_filter.mp hx).2
    rw [Nat.sub_self] at w
    cases w
    exact mem_image.mpr ⟨t,mem_univ _,rfl⟩
  intro i hi
  left
  have existsNext (x) : ∃ y, x ∈ stage i \ stage (i+1) →
      y ∈ stage (i+1) ∧ y ∈ N x ∧ x ∈ N y := by
    by_cases h : x ∈ stage i \ stage (i+1)
    · obtain ⟨t,w⟩ := (mem_filter.mp (mem_sdiff.mp h).1).2
      rw [show L-i = (L-(i+1))+1 by omega] at w
      cases w with
      | same =>
        exact False.elim ((mem_sdiff.mp h).2 (mem_filter.mpr ⟨mem_univ _,t,.same⟩))
      | cons _ edge rest =>
        exact ⟨_,fun _ => ⟨mem_filter.mpr ⟨mem_univ _,t,rest⟩,edge,g.symm _ _ edge⟩⟩
    exact ⟨x,fun he => False.elim (h he)⟩
  choose next h using existsNext
  exact ⟨next,N,fun y _ => (g.degree y).trans cap,h⟩

end FixedTierMixing.Proof
