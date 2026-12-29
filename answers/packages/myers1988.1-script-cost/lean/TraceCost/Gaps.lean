module
public import TraceCost.Flat
import Mathlib.Tactic
@[expose] public noncomputable section
namespace TraceCost
open Finset
open scoped Classical

variable {α : Type}

theorem same (A : List α) : Script unequal opening A A 0 A.length := by
  induction A with
  | nil => exact .done
  | cons a A ih => simpa [unequal] using Script.pair a a ih

theorem zero_iff {A B : List α} {c n : ℕ} (d : Script unequal opening A B c n)
    (z : c = 0) : A = B := by
  induction d with
  | done => rfl
  | pair a b _ ih =>
    have e : a = b := by
      by_contra h
      simp [unequal,h] at z
    rw [e,ih (by omega)]
  | del => simp [opening] at z
  | ins => simp [opening] at z

theorem one_gap {A B : List α} {c n : ℕ} (d : Script unequal opening A B c n)
    (h : c = 1) :
    (missingBlock A B ∨ missingBlock B A) ∧ n = min A.length B.length + 1 := by
  induction d with
  | done => contradiction
  | @pair A B c n a b _ ih =>
    have e : a = b := by
      by_contra h'
      simp [unequal,h'] at h
      omega
    have hz : c = 1 := by simpa [e,unequal] using h
    obtain ⟨u,w⟩ := ih hz
    subst b
    refine ⟨?_,by simp only [List.length_cons]; omega⟩
    rcases u with ⟨P,X,S,hX,rfl,rfl⟩ | ⟨P,X,S,hX,rfl,rfl⟩
    · exact .inl ⟨a::P,X,S,hX,rfl,rfl⟩
    · exact .inr ⟨a::P,X,S,hX,rfl,rfl⟩
  | @del A B c n X hx d _ =>
    have z : c = 0 := by unfold opening at h; omega
    have e := zero_iff d z
    have w := forced (by intro k _; simp [opening]) d z
    subst B
    exact ⟨.inl ⟨[],X,A,hx,rfl,rfl⟩,by simp [w.1]⟩
  | @ins A B c n X hx d _ =>
    have z : c = 0 := by unfold opening at h; omega
    have e := zero_iff d z
    have w := forced (by intro k _; simp [opening]) d z
    subst B
    exact ⟨.inr ⟨[],X,A,hx,rfl,rfl⟩,by simp [w.1]⟩

theorem prepend (P : List α) {A B : List α} {c n : ℕ} (d : Script unequal opening A B c n) :
    Script unequal opening (P++A) (P++B) c (n+P.length) := by
  induction P with
  | nil => simpa
  | cons a P ih => simpa [unequal, Nat.add_assoc] using Script.pair a a ih

theorem deliver {A B : List α} (h : missingBlock A B ∨ missingBlock B A) :
    ∃ n, Script unequal opening A B 1 n := by
  rcases h with ⟨P,X,S,hX,rfl,rfl⟩ | ⟨P,X,S,hX,rfl,rfl⟩
  · exact ⟨_,by simpa [opening] using prepend P (Script.del X hX (same S))⟩
  · exact ⟨_,by simpa [opening] using prepend P (Script.ins X hX (same S))⟩

theorem classified (A B : List α) : Best unequal opening A B (gapScore A B) := by
  unfold gapScore
  split_ifs with eq gap
  · subst B
    exact ⟨⟨_,same A⟩,fun _ _ _ => Nat.zero_le _⟩
  · refine ⟨deliver gap,?_⟩
    intro c n d
    by_contra! h
    exact eq (zero_iff d (by omega))
  · have ha : A ≠ [] := by
      rintro rfl
      exact gap (.inr ⟨[],B,[],Ne.symm eq,by simp,rfl⟩)
    have hb : B ≠ [] := by
      rintro rfl
      exact gap (.inl ⟨[],A,[],eq,by simp,rfl⟩)
    refine ⟨⟨2,by simpa [opening] using
      (Script.ins B hb (Script.del A ha (same [])))⟩,?_⟩
    intro c n d
    by_contra! h
    rcases (show c=0 ∨ c=1 by omega) with e | e
    · exact eq (zero_iff d e)
    · exact gap (one_gap d e).1

end TraceCost
