module

public import TemporalTraversal.Extend

set_option autoImplicit false

@[expose] public section

namespace TemporalTraversal
open Finset Relation

variable {X : Type} [DecidableEq X] {A B C D : Family X} {e f : Event}
    {a b c d u v : Cluster X} {l t w z : List (Cluster X)} {k n m : ℕ}
    {s r q : List (Family X)}

lemma spine_rank (g : Good w) (ok : k+1 ≤ w.length - 2) :
    OneRank (spine k w) (spine (k+1) w) := by
  induction k generalizing w with
  | zero =>
    match w with
    | [] | [_] | [_,_] => simp at ok
    | a :: b :: c :: w =>
      have ne : ((a ∪ b) :: c :: w).toFinset ≠ ((a ∪ c) :: (b ∪ c) :: w).toFinset := by
        intro eq
        have q := g.tree
        rw [eq] at q
        cases q.unique g.retic g.2
      have eq : a ∪ c ∪ (b ∪ c) = a ∪ b ∪ c := by ext; simp
      rw [tree_first,tree_first,ret_first,tree_first,eq]
      exact ⟨[_],_,_,_,by simp,spine_ne (by simp) _,ne,rfl,rfl⟩
  | succ k ih =>
    match w with
    | [] | [_] | [_,_] => simp at ok
    | a :: b :: c :: w =>
      rw [ret_first,ret_first]
      exact (ih g.pair (by simp at *;omega)).pre _

lemma climb (g : Good w) (ne : w ≠ []) (le : k ≤ m) (ok : m ≤ w.length - 2) :
    Route (Rising w.toFinset) (m-k) (spine k w) (spine m w) := by
  induction m with
  | zero =>
    have : k = 0 := by omega
    subst k;exact .stay ..
  | succ m ih =>
    by_cases h : k = m+1
    · subst k;exact .stay ..
    have q : Rising w.toFinset (spine m w) (spine (m+1) w) := by
      exact ⟨m,m+1,g.spine_ok ne (by omega),g.spine_ok ne ok,
        Nat.le_succ _,le_rfl,spine_rank g ok⟩
    exact ((ih (by omega) (by omega)).join (.single q)).slack (by omega)

lemma path_rise (f : Path A k n s r) : Route (Rising A) n s r :=
  f.map id fun _ _ q => ⟨k,k,q.1,q.2.1,le_rfl,Nat.le_succ _,q.2.2⟩

namespace Proof

/-- Traversal without backtracking in the reticulation count (`thm:monotone`). -/
theorem monotone_route {X : Type} [DecidableEq X]
    (A : Family X) (k j : ℕ) (c d : List (Family X)) (hA : Private A)
    (hc : InTier A k c) (hd : InTier A j d) (le : k ≤ j) :
    Route (Rising A) (22 * (A.card * (A.card + 1)) + (j-k)) c d := by
  have g : Good A.toList := ⟨nodup_toList _,by simpa⟩
  have bound : j ≤ A.card - 2 := by
    obtain ⟨_,f,rfl⟩ := hd
    exact f.limit hA
  have pos : A.Nonempty := by
    obtain ⟨_,f,_⟩ := hd
    cases f with
    | done => simp
    | cons f _ =>
      have q := (step_private _ _ _ hA f).2
      exact card_pos.mp (by omega)
  have q := climb g (by simpa using pos.ne_empty) le (by simpa using bound)
  rw [toList_toFinset] at q
  exact (((path_rise (tiers_to_spine hA hc)).join q).join
      (path_rise (tiers_to_spine hA hd).rev)).slack (by omega)

end Proof
end TemporalTraversal
