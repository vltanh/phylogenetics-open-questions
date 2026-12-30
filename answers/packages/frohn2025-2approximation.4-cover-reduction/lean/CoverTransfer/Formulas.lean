module

public import CoverTransfer.Exact

set_option autoImplicit false

@[expose] public section

namespace CoverTransfer

open Finset
open scoped BigOperators

noncomputable section

open scoped Classical

theorem flagsIff {V S : Type} (X : V → S → Bool) :
    partialFlags X ↔ ∃ p : V → Option S, ∀ v i, X v i = true ↔ p v = some i := by
  constructor
  · intro rule
    have one (v : V) : ∃ z : Option S, ∀ i, X v i = true ↔ z = some i := by
      by_cases h : ∃ i, X v i = true
      · obtain ⟨s,hs⟩ := h
        refine ⟨some s,fun i => ?_⟩
        by_cases eq : s = i
        · subst i
          exact iff_of_true hs rfl
        have p := (rule v s i eq).resolve_left (by simp [hs])
        simp [eq,p]
      push Not at h
      exact ⟨none,fun i => by simp [h i]⟩
    exact Classical.skolem.mp one
  rintro ⟨p,hp⟩ v i j ne
  by_cases a : X v i = true
  · right
    apply Bool.eq_false_iff.mpr
    exact fun b => ne (Option.some.inj (((hp v i).mp a).symm.trans ((hp v j).mp b)))
  exact Or.inl (Bool.eq_false_iff.mpr a)

theorem clauseRows {S : Type} (a b : Option S) (s : S) :
    implication a b s = twoClause (!(decide (a = some s))) (decide (b = some s)) ∧
    baseClause a b s = twoClause (decide (a = some s)) (decide (b = some s)) := by
  by_cases h : a = some s <;> by_cases g : b = some s <;>
    simp [implication,baseClause,flag,twoClause,h,g]

theorem splitClause (a b : Bool) :
    IsLeast {k | ∃ c, twoClause a c + twoClause (!c) b = k} (twoClause a b) := by
  constructor
  · exact ⟨!a,by cases a <;> cases b <;> rfl⟩
  rintro _ ⟨c,rfl⟩
  cases a <;> cases b <;> cases c <;> decide

private theorem rankedTrack {V R S : Type} (N : DAG V R S) (a b : V) (B : Finset V)
    (path : Route N.ordinary a b B) (i : V) (hi : i ∈ B) :
    N.rank i ≤ N.rank b := by
  induction path with
  | start => simp at hi
  | extend _ arc _ ih =>
    rcases mem_insert.mp hi with rfl|m
    · exact le_rfl
    exact (ih m).trans (N.rises _ _ arc).le

private theorem trackChoice {V R S : Type} [Fintype V] (N : DAG V R S) (r : R) :
    ∃ w B, Route N.ordinary (N.head r) w B ∧
      (N.fixed w = none ↔ ¬reachTip N r) ∧ (N.fixed w = none → dead N w) := by
  by_cases h : reachTip N r
  · obtain ⟨w,B,s,e,hs⟩ := h
    have a : reachTip N r := ⟨w,B,s,e,hs⟩
    exact ⟨w,B,e,by simp [a,hs],by simp [hs]⟩
  let F := univ.filter fun v => ∃ B, Route N.ordinary (N.head r) v B
  have hf : F.Nonempty := ⟨N.head r,mem_filter.mpr ⟨mem_univ _,_,.start⟩⟩
  obtain ⟨w,m,high⟩ := exists_max_image F N.rank hf
  obtain ⟨B,e⟩ := (mem_filter.mp m).2
  have free : N.fixed w = none := by
    cases g : N.fixed w with
    | none => rfl
    | some s => exact (h ⟨w,B,s,e,g⟩).elim
  refine ⟨w,B,e,iff_of_true free h,fun _ => ⟨free,?_⟩⟩
  intro v arc
  have lt := N.rises v w arc
  have new : v ∉ B := fun bad => lt.not_ge (rankedTrack N _ _ _ e v bad)
  exact lt.not_ge (high v (mem_filter.mpr ⟨mem_univ _,_,.extend e arc new⟩))

theorem optimalTracks {V R S : Type} [Fintype V] [Fintype R] (N : DAG V R S) :
    ∃ A : Tracks N, unanchored A = noTaxon N ∧
      (unanchored A).card ≤ (univ.filter (dead N)).card := by
  choose tip edges ch eq sink using trackChoice N
  let A : Tracks N := ⟨tip,edges,ch⟩
  refine ⟨A,?_,?_⟩
  · ext r
    simp [unanchored,noTaxon,anchor,A,eq]
  apply card_le_card_of_injOn A.tip
  · intro r hr
    exact mem_filter.mpr ⟨mem_univ _,sink r (mem_filter.mp hr).2⟩
  intro r _ s _ h
  change A.tip r = A.tip s at h
  have q := A.chain r
  rw [h] at q
  have e := sameSource _ _ _ _ (N.separate r) (N.separate s) _ _ q (A.chain s)
  exact Option.some.inj (((N.index _ _).mpr e).symm.trans ((N.index _ s).mpr rfl))

theorem omnianBudget {V R S : Type} [Fintype V] [Fintype R] [Fintype S] [Nonempty S]
    (N : DAG V R S) (k : ℕ) (T : Finset (R → Tag))
    (family : universalTags T (k + (univ.filter (dead N)).card)) :
    ∃ A : Tracks N, unanchored A = noTaxon N ∧
      ((∃ x b, matchesTips N x ∧ switchCost N x b ≤ k) ↔
        ∃ tag ∈ T, ∃ p, fixedIndicators N p ∧ compatible A tag p ∧ soft A tag p ≤ k) := by
  obtain ⟨A,eq,le⟩ := optimalTracks N
  exact ⟨A,eq,budgetReduction N A k T fun B hb => family B (hb.trans (Nat.add_le_add_left le _))⟩

end
end CoverTransfer
