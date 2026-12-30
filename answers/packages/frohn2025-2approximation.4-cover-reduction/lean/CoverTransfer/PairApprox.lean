module

public import CoverTransfer.Formulas

set_option autoImplicit false

@[expose] public section

namespace CoverTransfer

open Finset
open scoped BigOperators

noncomputable section

open scoped Classical

private theorem missTotal {V R S : Type} [Fintype V] [Fintype R] (N : DAG V R S)
    (A : Tracks N) (x : V → S) (tips : matchesTips N x) :
    (∑ r, misses A x r) ≤ ∑ v, edgeDiff N x v := by
  rw [splitArcs N A]
  apply le_add_left
  apply sum_le_sum
  intro r _
  unfold misses
  cases e : anchor A r with
  | none => exact Nat.zero_le _
  | some d =>
    have h := tips _ _ e
    by_cases z : (∑ v ∈ A.edges r, edgeDiff N x v) = 0
    · have eq := (pathLoss N x _ _ _ (A.chain r) z).trans h
      simp [edit,eq]
    simp only [edit]
    split <;> omega

private theorem supportIdentity {S : Type} [Fintype S] (a x d : S) :
    support (some x) (some a) d = if x = d then 0 else edit a x := by
  rw [(arrowSum _ _).2.2,← (arrowSum _ _).1,backwardFull]

private theorem bothEdits {S : Type} (a b x : S) :
    edit a x + edit b x ≤ 1 + among a b x := by
  by_cases h : x = a
  · subst x
    simp [edit,among]
    split <;> omega
  by_cases k : x = b
  · subst x
    simp [edit,among,Ne.symm h]
  simp [edit,among,h,k,Ne.symm h,Ne.symm k]

private theorem pairToll {V R S : Type} [Fintype S] (N : DAG V R S)
    (A : Tracks N) (x : V → S) (guess : R → Bool)
    (agree : ∀ r, anchor A r = none → guess r = (goodTag A x r).1) (r : R) :
    reticClauses A (oneSide A guess false) (full x) r +
    reticClauses A (oneSide A guess true) (full x) r ≤
    2 * reticDiff N x r + 3 * misses A x r := by
  cases h : anchor A r with
  | none =>
    simp [reticClauses,h,full,misses,oneSide,agree _ h,backwardFull,parentFit,two_mul]
  | some d =>
    simp only [reticClauses,h,full,fullBase,oneSide,ite_eq_right (show (some d) ≠ none by simp),misses,supportIdentity]
    by_cases same : x (N.head r) = d
    · simp [reticDiff,same,edit,two_mul]
    have a := bothEdits (x (N.parent r false)) (x (N.parent r true)) (x (N.head r))
    have lo : among (x (N.parent r false)) (x (N.parent r true)) d ≤ 1 := by
      unfold among
      split <;> omega
    let γ := among (x (N.parent r false)) (x (N.parent r true)) d
    have c : (γ + edit (x (N.parent r false)) (x (N.head r))) +
        (γ + edit (x (N.parent r true)) (x (N.head r))) ≤ 2 * reticDiff N x r + 3 * 1 := by
      unfold γ reticDiff
      omega
    simpa only [edit,ite_eq_right same] using c

theorem averageTags {V R S : Type} [Fintype V] [Fintype R] [Fintype S]
    (N : DAG V R S) (A : Tracks N) (x : V → S) (tips : matchesTips N x)
    (guess : R → Bool) (agree : ∀ r, anchor A r = none → guess r = (goodTag A x r).1) :
    soft A (oneSide A guess false) (full x) + soft A (oneSide A guess true) (full x) ≤
      5 * objective N x := by
  have eq (b : Bool) : soft A (oneSide A guess b) (full x) =
      (∑ v, edgeDiff N x v) + (∑ r, reticClauses A (oneSide A guess b) (full x) r) := by
    rw [splitArcs N A,add_assoc,← sum_add_distrib,soft]
    have e (r : R) : reversal A (oneSide A guess b) r = none := by simp [oneSide,reversal]
    simp only [taggedCost,e,edgeFull]
  have t := sum_le_sum (s := univ) (fun r _ => pairToll N A x guess agree r)
  rw [sum_add_distrib,sum_add_distrib,← mul_sum,← mul_sum] at t
  have a := missTotal N A x tips
  rw [eq,eq,objective]
  omega

theorem approximateTags {V R S : Type} [Fintype V] [Fintype R] [Fintype S]
    (N : DAG V R S) (A : Tracks N) (x : V → S) (tips : matchesTips N x) :
    ∃ g b, compatible A (oneSide A g b) (full x) ∧
      2 * soft A (oneSide A g b) (full x) ≤ 5 * objective N x := by
  let g (r : R) := (goodTag A x r).1
  have h (b : Bool) : compatible A (oneSide A g b) (full x) := by
    intro r d a
    simp [oneSide,reversal] at a
  have w := averageTags N A x tips g (fun _ _ => rfl)
  by_cases lo : 2 * soft A (oneSide A g false) (full x) ≤ 5 * objective N x
  · exact ⟨g,false,h _,lo⟩
  exact ⟨g,true,h _,by omega⟩

end
end CoverTransfer
