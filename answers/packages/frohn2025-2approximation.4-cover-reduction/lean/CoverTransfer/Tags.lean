module

public import CoverTransfer.Backward

set_option autoImplicit false

@[expose] public section

namespace CoverTransfer

open Finset
open scoped BigOperators

noncomputable section

open scoped Classical

private theorem chosenBound {V R S : Type} (N : DAG V R S) (r : R)
    (x : V → S) (b : Bool) (a : S) (h : x (N.head r) = a)
    (u : Option S) (f : u = some a → x (N.parent r b) = a) :
    reticDiff N x r ≤ 1 - flag u a := by
  by_cases e : u = some a
  · have q := f e
    cases b <;> simp [reticDiff,among,h,q]
  simp [flag,e]
  unfold reticDiff among
  split <;> omega

private theorem baseBound {V R S : Type} (N : DAG V R S) (r : R)
    (x : V → S) (p : V → Option S) (d : S)
    (hold : ∀ v s, p v = some s → x v = s)
    (same : x (N.head r) = d) :
    reticDiff N x r ≤ baseClause (p (N.parent r false)) (p (N.parent r true)) d := by
  by_cases a : p (N.parent r false) = some d
  · simp [reticDiff,among,same,hold _ _ a]
  by_cases b : p (N.parent r true) = some d
  · simp [reticDiff,among,same,hold _ _ b]
  simp [baseClause,flag,a,b]
  unfold reticDiff among
  split <;> omega

private theorem creditBound {V R S : Type} (N : DAG V R S) (A : Tracks N)
    (tag : R → Tag) (p : V → Option S) (ok : compatible A tag p) (r : R)
    (d : S) (h : anchor A r = some d) :
    rebate A tag p r ≤ baseClause (p (N.parent r false)) (p (N.parent r true)) d := by
  unfold rebate
  by_cases e : (tag r).2 = true
  · have a : reversal A tag r = some d := by simp [reversal,e,h]
    rw [a]
    by_cases q : p (N.head r) = some d
    · simp [flag,q]
    simp [baseClause,flag,q,(ok _ _ a false).resolve_left q,(ok _ _ a true).resolve_left q]
  simp [reversal,e]

theorem taggedReticBound {V R S : Type} [Fintype S] (N : DAG V R S)
    (A : Tracks N) (tag : R → Tag) (p : V → Option S) (x : V → S)
    (fills : completion N tag p x) (ok : compatible A tag p) (r : R) :
    reticDiff N x r + rebate A tag p r ≤ reticClauses A tag p r := by
  have free (h : p (N.head r) = none) : reticDiff N x r = 0 := by
    have eq : parentAt N tag (N.head r) = some (N.parent r (tag r).1) := by
      simp [parentAt,N.separate,(N.index _ r).mpr rfl]
    have t := fills.2 _ _ h eq
    cases e : (tag r).1 <;> rw [e] at t <;> simp [reticDiff,among,t]
  unfold reticClauses
  cases h : anchor A r with
  | none =>
    have z : rebate A tag p r = 0 := by simp [rebate,reversal,h]
    rw [z,Nat.add_zero]
    cases e : p (N.head r) with
    | none => simp [free e]
    | some s =>
      rw [(arrowSum _ _).1]
      exact chosenBound N r x _ s (fills.1 _ _ e) _ (fills.1 _ _)
  | some d =>
    dsimp only
    have t := creditBound N A tag p ok r d h
    cases e : p (N.head r) with
    | none =>
      rw [free e,Nat.zero_add]
      exact t.trans (Nat.le_add_right _ _)
    | some s =>
      rw [(arrowSum _ _).2.2]
      by_cases same : s = d
      · subst s
        have a := baseBound N r x p d fills.1 (fills.1 _ _ e)
        have z : rebate A tag p r = 0 := by
          cases y : (tag r).2 <;> simp [rebate,reversal,h,e,flag,y]
        rw [z,Nat.add_zero]
        exact a.trans (Nat.le_add_right _ _)
      rw [ite_eq_right same]
      have q := chosenBound N r x (tag r).1 s (fills.1 _ _ e)
        (p (N.parent r (tag r).1)) (fills.1 _ _)
      rw [Nat.add_comm]
      exact Nat.add_le_add t q

theorem softDecodes {V R S : Type} [Fintype V] [Fintype R] [Fintype S] [Nonempty S]
    (N : DAG V R S) (A : Tracks N) (tag : R → Tag) (p : V → Option S)
    (tips : fixedIndicators N p) (ok : compatible A tag p) :
    ∃ x, matchesTips N x ∧ objective N x ≤ soft A tag p := by
  obtain ⟨x,fill⟩ := completeIndicators N tag p
  refine ⟨x,fun v s a => fill.1 v s (tips v s a),?_⟩
  have lo (r : R) : (∑ v ∈ A.edges r, edgeDiff N x v) + reticDiff N x r ≤
      taggedCost A tag p r := by
    have a := sum_le_sum (s := A.edges r) fun v _ => edgeBound N tag p x fill v
    have b := taggedReticBound N A tag p x fill ok r
    have z := trackRebate N A tag p tips r
    unfold taggedCost
    omega
  rw [objective,splitArcs N A,add_assoc,← sum_add_distrib,soft]
  exact Nat.add_le_add (sum_le_sum fun v _ => edgeBound N tag p x fill v)
    (sum_le_sum fun r _ => lo r)

end
end CoverTransfer
