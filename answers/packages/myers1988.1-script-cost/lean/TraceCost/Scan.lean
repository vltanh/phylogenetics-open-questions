module
public import TraceCost.Gaps
import Mathlib.Tactic
@[expose] public noncomputable section
namespace TraceCost
open Finset
open scoped Classical

variable {α : Type}

theorem shorter {A B : List α} (d : missingBlock A B) : B.length < A.length := by
  obtain ⟨P,X,S,h,rfl,rfl⟩ := d
  have := List.length_pos_of_ne_nil h
  simpa using this

theorem test {A B : List α} {l r : ℕ}
    (left : longest (common A B) l) (right : longest (tailCommon A B) r) :
    missingBlock A B ↔ B.length < A.length ∧ B.length ≤ l+r := by
  constructor
  · intro d
    refine ⟨shorter d,?_⟩
    obtain ⟨P,X,S,h,rfl,rfl⟩ := d
    have hl : P.length ≤ l := by
      apply left.2
      unfold common
      rw [List.append_assoc,List.take_append_length,List.take_append_length]
      simp
    have hr : S.length ≤ r := by
      apply right.2
      unfold tailCommon
      rw [show (P++X++S).length = (P++X).length+S.length from List.length_append,
        show (P++S).length = P.length+S.length from List.length_append,
        Nat.add_sub_cancel,Nat.add_sub_cancel,List.drop_append_length,List.drop_append_length]
      exact ⟨by omega,by omega,rfl⟩
    rw [List.length_append]
    omega
  · rintro ⟨lt,cover⟩
    obtain ⟨la,lb,lp⟩ := left.1
    obtain ⟨ra,rb,rp⟩ := right.1
    let d := A.length - B.length
    have s : A.drop (l+d) = B.drop l := by
      have e := congrArg (List.drop (l+r-B.length)) rp
      rw [List.drop_drop,List.drop_drop,show A.length - r + (l+r-B.length) = l+d by
        unfold d; omega,show B.length - r + (l+r-B.length) = l by omega] at e
      exact e
    refine ⟨A.take l,(A.drop l).take d,B.drop l,?_,?_,?_⟩
    · apply List.ne_nil_of_length_pos
      rw [List.length_take,List.length_drop]
      unfold d
      omega
    · rw [List.append_assoc, ← s, ← List.drop_drop,List.take_append_drop,List.take_append_drop]
    · rw [lp,List.take_append_drop]

theorem scan {A B : List α} {l r : ℕ}
    (left : longest (common A B) l) (right : longest (tailCommon A B) r)
    (order : B.length ≤ A.length) :
    Best unequal opening A B
      (if A.length = B.length then (if l = B.length then 0 else 2)
        else if B.length ≤ l+r then 1 else 2) := by
  suffices h : gapScore A B = (if A.length = B.length then (if l = B.length then 0 else 2)
        else if B.length ≤ l+r then 1 else 2) by
    rw [← h]
    exact classified A B
  have no : ¬ missingBlock B A := fun d => (shorter d).not_ge order
  have eq : A = B ↔ A.length = B.length ∧ l = B.length := by
    constructor
    · rintro rfl
      exact ⟨rfl,le_antisymm left.1.1 (left.2 _ ⟨le_rfl,le_rfl,rfl⟩)⟩
    · rintro ⟨e,t⟩
      have u := left.1.2.2
      rw [t, ← e,List.take_length,e,List.take_length] at u
      exact u
  simp only [gapScore,no,or_false,test left right,eq]
  split_ifs <;> simp_all
  omega

end TraceCost
