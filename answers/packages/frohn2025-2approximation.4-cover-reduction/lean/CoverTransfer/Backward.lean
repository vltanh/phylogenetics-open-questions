module

public import CoverTransfer.Tracks

set_option autoImplicit false

@[expose] public section

namespace CoverTransfer

open Finset
open scoped BigOperators

noncomputable section

open scoped Classical

theorem arrowSum {S : Type} [Fintype S] (a : Option S) (s : S) :
    backward a (some s) = 1 - flag a s ∧
      backward a none = 0 ∧
      ∀ d, support (some s) a d = if s = d then 0 else 1 - flag a s := by
  have t (i : S) : implication (some s) a i =
      if i = s then 1 - flag a i else 0 := by
    by_cases e : i = s
    · subst i
      simp [implication,flag]
    simp [implication,flag,Ne.symm e,e]
  refine ⟨?_,?_,?_⟩
  · simp [backward,t]
  · simp [backward,implication,flag]
  intro d
  have b (i : S) : (if i = d then 0 else implication (some s) a i) =
      if i = s then (if s = d then 0 else 1 - flag a i) else 0 := by
    by_cases e : i = s
    · subst i
      simp [t]
    simp [t,e]
  unfold support
  simp only [b]
  exact Fintype.sum_ite_eq' _ _

private theorem oneArrow {S : Type} (a b : Option S) (d : S) :
    implication a b d + flag b d = implication b a d + flag a d := by
  unfold implication
  omega

theorem reverseImplication {S : Type} [Fintype S] (a b : Option S) (d : S) :
    directed a b d + flag b d = backward a b + flag a d := by
  unfold directed backward
  rw [← sum_erase_add univ _ (mem_univ d),← sum_erase_add univ (implication b a) (mem_univ d)]
  have h : (∑ s ∈ univ.erase d, if d = s then implication a b s else implication b a s) =
      ∑ s ∈ univ.erase d, implication b a s :=
    sum_congr rfl fun s hs => ite_eq_right (Ne.symm (mem_erase.mp hs).1)
  rw [h,ite_eq_left rfl,add_assoc,oneArrow,← add_assoc]

private theorem telescope {V R S : Type} [Fintype S] (N : DAG V R S)
    (p : V → Option S) (a b : V) (A : Finset V) (track : Route N.ordinary a b A)
    (d : S) : (∑ v ∈ A, edgeClauses N p v (some d)) + flag (p b) d =
      (∑ v ∈ A, edgeClauses N p v none) + flag (p a) d := by
  induction track with
  | start => rfl
  | @extend x A y _ arc fresh ih =>
    rw [sum_insert fresh,sum_insert fresh]
    simp only [edgeClauses,arc] at *
    have key := reverseImplication (p x) (p y) d
    omega

theorem trackRebate {V R S : Type} [Fintype S] (N : DAG V R S) (A : Tracks N)
    (tag : R → Tag) (p : V → Option S) (tips : fixedIndicators N p) (r : R) :
    (∑ v ∈ A.edges r, edgeClauses N p v (reversal A tag r)) + rebate A tag p r =
      (∑ v ∈ A.edges r, edgeClauses N p v none) := by
  unfold rebate
  cases e : reversal A tag r with
  | none => simp
  | some d =>
    have h : N.fixed (A.tip r) = some d := by
      unfold reversal at e
      split at e
      · exact e
      cases e
    have q := telescope N p _ _ _ (A.chain r) d
    have last : flag (p (A.tip r)) d = 1 := by simp [flag,tips _ _ h]
    have atMost : flag (p (N.head r)) d ≤ 1 := by unfold flag; split <;> omega
    rw [last] at q
    simp only
    omega

theorem backwardFull {S : Type} [Fintype S] (a b : S) :
    backward (some a) (some b) = edit a b := by
  rw [(arrowSum _ _).1]
  by_cases h : a = b <;> simp [flag,edit,h]

private theorem chargedLabel {S : Type} (y s : S) (a : Option S)
    (kept : a = some s → y = s) :
    edit y s ≤ 1 - flag a s := by
  by_cases h : a = some s
  · simp [edit,kept h]
  simp [flag,h]
  unfold edit
  split <;> omega

theorem edgeBound {V R S : Type} [Fintype S] (N : DAG V R S)
    (tag : R → Tag) (p : V → Option S) (x : V → S) (fills : completion N tag p x)
    (v : V) : edgeDiff N x v ≤ edgeClauses N p v none := by
  unfold edgeDiff edgeClauses
  cases h : N.ordinary v with
  | none => exact le_rfl
  | some a =>
    cases e : p v with
    | none =>
      have t := fills.2 v a e (by simp [parentAt,h])
      simp [edit,t]
    | some s =>
      simp only [fills.1 _ _ e,(arrowSum _ _).1]
      exact chargedLabel _ _ _ (fills.1 a s)

theorem edgeFull {V R S : Type} [Fintype S] (N : DAG V R S)
    (x : V → S) (v : V) : edgeClauses N (full x) v none = edgeDiff N x v := by
  unfold edgeDiff edgeClauses
  cases N.ordinary v with
  | none => rfl
  | some a => exact backwardFull _ _

end
end CoverTransfer
