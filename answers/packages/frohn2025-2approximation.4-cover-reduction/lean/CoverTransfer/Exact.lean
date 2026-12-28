module

public import CoverTransfer.Tags

set_option autoImplicit false

@[expose] public section

namespace CoverTransfer

open Finset
open scoped BigOperators

noncomputable section

open scoped Classical

private theorem chosenParent {S : Type} (x a b : S) :
    edit (if x ≠ a then b else a) x = among a b x := by
  by_cases h : x = a
  · subst x
    simp [edit,among]
  by_cases k : x = b
  · subst x
    simp [edit,among,h]
  simp [edit,among,h,k,Ne.symm k]

theorem parentFit {V R S : Type} (N : DAG V R S) (A : Tracks N)
    (x : V → S) (r : R) :
    edit (x (N.parent r (goodTag A x r).1)) (x (N.head r)) = reticDiff N x r := by
  unfold goodTag reticDiff
  by_cases h : x (N.head r) = x (N.parent r false)
  · simp [h,edit,among]
  simpa [h] using chosenParent (x (N.head r)) (x (N.parent r false)) (x (N.parent r true))

theorem fullBase {S : Type} (a b s : S) :
    baseClause (some a) (some b) s = among a b s := by
  by_cases h : s = a
  · subst s
    simp [baseClause,flag,among]
  by_cases k : s = b
  · subst s
    simp [baseClause,flag,among]
  simp [baseClause,flag,among,h,k,Ne.symm h,Ne.symm k]

private theorem fullRebate {V R S : Type} (N : DAG V R S) (A : Tracks N)
    (x : V → S) (r : R) (d : S) (pin : anchor A r = some d) (ne : x (N.head r) ≠ d) :
    rebate A (fun j => goodTag A x j) (full x) r =
      baseClause (full x (N.parent r false)) (full x (N.parent r true)) d := by
  unfold full
  rw [fullBase]
  by_cases l : d = x (N.parent r false)
  · simp [rebate,reversal,goodTag,pin,l,among]
  by_cases a : d = x (N.parent r true)
  · simp [rebate,reversal,goodTag,pin,a,among]
  simp [rebate,reversal,goodTag,pin,among,l,a,flag,ne]

theorem tagFeasible {V R S : Type} [Fintype R] (N : DAG V R S) (A : Tracks N)
    (x : V → S) (tag : R → Tag)
    (h : ∀ r ∈ exceptional A x, tag r = goodTag A x r) :
    compatible A tag (full x) := by
  intro r d hd b
  by_cases eq : x (N.head r) = d
  · exact Or.inl (congrArg some eq)
  have pin : anchor A r = some d := by
    unfold reversal at hd
    split at hd
    · assumption
    cases hd
  right
  have t := h r (mem_filter.mpr ⟨mem_univ _,by simp [pin,Ne.symm eq]⟩)
  intro k
  have val := Option.some.inj k
  cases b <;> simp [reversal,t,goodTag,pin,val] at hd

theorem exactTagFee {V R S : Type} [Fintype S] [Fintype R] (N : DAG V R S)
    (A : Tracks N) (x : V → S) (tag : R → Tag)
    (h : ∀ r ∈ exceptional A x, tag r = goodTag A x r) (r : R) :
    reticClauses A tag (full x) r = reticDiff N x r + rebate A tag (full x) r := by
  unfold reticClauses
  cases e : anchor A r with
  | none =>
    have t := h r (mem_filter.mpr ⟨mem_univ _,by simp [e]⟩)
    simp [full,t,backwardFull,parentFit,rebate,reversal,e]
  | some d =>
    simp only [full,fullBase,(arrowSum _ _).2.2]
    by_cases eq : x (N.head r) = d
    · have a : rebate A tag (full x) r = 0 := by
        cases w : (tag r).2 <;> simp [rebate,reversal,e,flag,full,w,eq]
      simp [a,eq,reticDiff]
    have t := h r (mem_filter.mpr ⟨mem_univ _,by simp [e,Ne.symm eq]⟩)
    have a : rebate A tag (full x) r =
        among (x (N.parent r false)) (x (N.parent r true)) d := by
      have u := fullRebate N A x r d e eq
      simp only [full,fullBase] at u
      simpa only [rebate,reversal,full,t] using u
    rw [a,ite_eq_right eq,t,← (arrowSum _ _).1,backwardFull,parentFit,Nat.add_comm]

theorem softEncodes {V R S : Type} [Fintype V] [Fintype R] [Fintype S]
    (N : DAG V R S) (A : Tracks N) (x : V → S) (tips : matchesTips N x)
    (tag : R → Tag) (h : ∀ r ∈ exceptional A x, tag r = goodTag A x r) :
    fixedIndicators N (full x) ∧ compatible A tag (full x) ∧
      soft A tag (full x) = objective N x := by
  have f : fixedIndicators N (full x) := fun v c hv => congrArg some (tips v c hv)
  refine ⟨f,tagFeasible N A x tag h,?_⟩
  have q (r : R) : taggedCost A tag (full x) r =
      (∑ v ∈ A.edges r, edgeDiff N x v) + reticDiff N x r := by
    have a := trackRebate N A tag _ f r
    simp only [edgeFull] at a
    rw [taggedCost,exactTagFee N A x tag h]
    omega
  rw [objective,splitArcs N A,add_assoc,← sum_add_distrib,soft]
  simp only [q,edgeFull]

theorem budgetReduction {V R S : Type} [Fintype V] [Fintype R] [Fintype S] [Nonempty S]
    (N : DAG V R S) (A : Tracks N) (k : ℕ) (T : Finset (R → Tag))
    (univTags : universalTags T (k + (unanchored A).card)) :
    (∃ x b, matchesTips N x ∧ switchCost N x b ≤ k) ↔
    ∃ tag ∈ T, ∃ p, fixedIndicators N p ∧ compatible A tag p ∧ soft A tag p ≤ k := by
  constructor
  · rintro ⟨x,b,tips,low⟩
    have cost := ((chooseSwitch N x).2 ⟨b,rfl⟩).trans low
    have cnt := exceptionalBound N A x tips
    have size : (exceptional A x).card ≤ k + (unanchored A).card := by
      unfold objective at cost
      omega
    obtain ⟨tag,h,hf⟩ := univTags _ size (goodTag A x)
    obtain ⟨fixed,ok,eq⟩ := softEncodes N A x tips tag hf
    exact ⟨tag,h,full x,fixed,ok,eq.le.trans cost⟩
  rintro ⟨tag,_,p,tips,ok,low⟩
  obtain ⟨x,hx,h⟩ := softDecodes N A tag p tips ok
  obtain ⟨b,hb⟩ := (chooseSwitch N x).1
  exact ⟨x,b,hx,hb.le.trans (h.trans low)⟩

end
end CoverTransfer
