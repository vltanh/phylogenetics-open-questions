module

public import TemporalTraversal.Project

set_option autoImplicit false

@[expose] public section

namespace TemporalTraversal
open Finset Relation

variable {X : Type} [DecidableEq X] {A B C D : Family X} {e f : Event}
    {a b c d u v : Cluster X} {l t w z : List (Cluster X)} {k n m : ℕ}
    {s r q : List (Family X)}

namespace Proof

/-- A parent function with bounded depth (`thm:parent`). -/
theorem bounded_parent {X : Type} [DecidableEq X]
    (A : Family X) (k : ℕ) (target : List (Family X))
    (hA : Private A) (ht : InTier A k target) :
    ∃ parent : List (Family X) → Option (List (Family X)),
      parent target = none ∧
      (∀ c, InTier A k c → c ≠ target →
        ∃ d, parent c = some d ∧ TierMove A k c d) ∧
      (∀ c, InTier A k c → ∃ m ≤ 22 * (A.card * (A.card + 1)),
        (fun x => (parent x).getD x)^[m] c = target) := by
  classical
  have reach (c) (h : InTier A k c) : ∃ n, Path A k n c target :=
    ⟨_,quadratic_route _ _ _ _ hA h ht⟩
  let dist (c) (h : InTier A k c) := Nat.find (reach c h)
  have closer (c) (h : InTier A k c) (ne : c ≠ target) :
      ∃ d, TierMove A k c d ∧ Path A k (dist c h - 1) d target ∧ 0 < dist c h := by
    have q : Path A k (dist c h) c target := Nat.find_spec (reach c h)
    generalize dist c h = l at q ⊢
    cases q with
    | stay => contradiction
    | advance g p => exact ⟨_,g,p,Nat.zero_lt_succ _⟩
  let parent (c) := if h : InTier A k c ∧ c ≠ target then some (closer c h.1 h.2).choose
    else none
  have follow (c) (h : InTier A k c) (ne : c ≠ target) :
      ∃ d, parent c = some d ∧ TierMove A k c d ∧ ∃ g : InTier A k d, dist d g < dist c h := by
    obtain ⟨i,j,u⟩ := (closer c h ne).choose_spec
    refine ⟨_,by simp [parent,h,ne],i,i.2.1,?_⟩
    exact (Nat.find_min' (reach _ i.2.1) j).trans_lt (by omega)
  refine ⟨parent,by simp [parent],?_,?_⟩
  · intro c h ne
    obtain ⟨d,p,q,_⟩ := follow c h ne
    exact ⟨d,p,q⟩
  intro c h
  suffices ∃ m ≤ dist c h, (fun x => (parent x).getD x)^[m] c = target by
    obtain ⟨m,l,e⟩ := this
    exact ⟨m,l.trans (Nat.find_min' (reach c h) (quadratic_route _ _ _ _ hA h ht)),e⟩
  generalize he : dist c h = n
  induction n using Nat.strong_induction_on generalizing c with
  | ind n ih =>
    by_cases eq : c = target
    · exact ⟨0,Nat.zero_le _,eq⟩
    obtain ⟨d,p,_,g,t⟩ := follow c h eq
    obtain ⟨m,r,w⟩ := ih (dist d g) (by omega) d g rfl
    exact ⟨m+1,by omega,by rw [Function.iterate_succ_apply];simpa only [p,Option.getD_some] using w⟩

/-- Eventual arrival from every valid chain (`cor:parent`). -/
theorem convergent_route {X : Type} [DecidableEq X]
    (A : Family X) (k : ℕ) (target : List (Family X))
    (hA : Private A) (ht : InTier A k target) :
    ∃ parent : List (Family X) → Option (List (Family X)),
      parent target = none ∧
      (∀ c, InTier A k c → c ≠ target →
        ∃ d, parent c = some d ∧ TierMove A k c d) ∧
      (∀ c, InTier A k c →
        ∃ m : ℕ, (fun x => (parent x).getD x)^[m] c = target) := by
  obtain ⟨u,i,j,h⟩ := bounded_parent A k target hA ht
  refine ⟨u,i,j,?_⟩
  intro c g
  obtain ⟨m,_,eq⟩ := h c g
  exact ⟨m,eq⟩

end Proof
end TemporalTraversal
