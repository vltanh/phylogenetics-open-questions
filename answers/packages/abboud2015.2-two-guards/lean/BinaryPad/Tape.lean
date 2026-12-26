module
public import BinaryPad.Frame
@[expose] public noncomputable section
namespace BinaryPad
open scoped Classical
open Finset

open Letter

theorem split_match {u w r : Word} {d : Letter} (h : (u ++ d :: w).Sublist r) :
    ∃ p q : Word, r = p ++ d :: q ∧ u.Sublist p ∧ w.Sublist q := by
  induction r generalizing u with
  | nil => simp at h
  | cons a t ih =>
    rcases List.sublist_cons_iff.mp h with z|⟨r,e,y⟩
    · obtain ⟨p,q,rfl,hp,hq⟩ := ih z
      exact ⟨a::p,q,rfl,hp.cons a,hq⟩
    cases u with
    | nil =>
      simp at e
      obtain ⟨rfl,rfl⟩ := e
      exact ⟨[],t,rfl,List.nil_sublist _,y⟩
    | cons b l =>
      simp only [List.cons_append,List.cons.injEq] at e
      obtain ⟨rfl,rfl⟩ := e
      obtain ⟨p,q,rfl,hp,hq⟩ := ih y
      exact ⟨b::p,q,rfl,hp.cons_cons b,hq⟩

theorem split_at {x y u v : Word} {c : Letter} (h : x ++ c :: y = u ++ v) :
    (∃ b, u = x ++ c :: b ∧ y = b ++ v) ∨
    (∃ a, x = u ++ a ∧ v = a ++ c :: y) := by
  rcases List.append_eq_append_iff.mp h with ⟨l,rfl,p⟩ | ⟨l,rfl,p⟩
  · cases l with
    | nil => exact Or.inr ⟨[],by simp,by simpa using p.symm⟩
    | cons a l =>
      simp at p
      obtain ⟨rfl,rfl⟩ := p
      exact Or.inl ⟨l,rfl,rfl⟩
  exact Or.inr ⟨l,rfl,p⟩

theorem tape_add (a m n : ℕ) : tape a (m+n) = tape a m ++ tape a n := by
  simp only [tape,repeatW,List.replicate_add,List.flatten_append]

theorem tape_zero (a : ℕ) : tape a 0 = [] := by simp [tape,repeatW]

theorem tape_one (a : ℕ) : tape a 1 = run a := by simp [tape,repeatW]

theorem tape_succ (a n : ℕ) : tape a (n+1) = tape a n ++ run a := by
  rw [tape_add,tape_one]

theorem tape_mem {x : Letter} {a n : ℕ} (h : x ∈ tape a n) : x = zero ∨ x = one := by
  induction n with
  | zero => simp [tape_zero] at h
  | succ n ih =>
    rw [tape_succ] at h
    rcases List.mem_append.mp h with j|j
    · exact ih j
    simp [run] at j
    aesop

theorem tape_zeros (a n : ℕ) : (tape a n).count zero = a*n := by
  induction n with
  | zero => simp [tape_zero]
  | succ n ih =>
    rw [tape_succ,List.count_append,ih]
    simp [run,Nat.mul_succ]

theorem run_fits (a b r : ℕ) (h : r ≤ a*b) (p : 0 < b) :
    (run r).Sublist (tape a b) := by
  cases b with
  | zero => omega
  | succ b =>
    rw [tape_succ,run,run,← List.append_assoc]
    apply List.Sublist.append_right
    rw [List.replicate_sublist_iff,List.count_append,tape_zeros]
    simpa [Nat.mul_succ] using h

theorem tape_split {a n : ℕ} {x y : Word} (e : x ++ one :: y = tape a n) :
    ∃ b c, n = b + c ∧ 0 < b ∧ x ++ [one] = tape a b ∧ y = tape a c := by
  induction n generalizing y with
  | zero => simp [tape_zero] at e
  | succ n ih =>
    rw [tape_succ] at e
    rcases split_at e with ⟨t,eq,rfl⟩|⟨t,rfl,eq⟩
    · obtain ⟨b,c,p,q,h,rfl⟩ := ih eq.symm
      exact ⟨b,c+1,by omega,q,h,(tape_succ a c).symm⟩
    unfold run at eq
    rcases split_at eq.symm with ⟨s,h,_⟩ | ⟨s,rfl,w⟩
    · have z : one ∈ List.replicate a zero := by rw [h];simp
      simp at z
    have m := congrArg List.length w
    simp at m
    have z : s.length = 0 := by omega
    have u : y.length = 0 := by omega
    obtain rfl := List.length_eq_zero_iff.mp z
    obtain rfl := List.length_eq_zero_iff.mp u
    exact ⟨n+1,0,rfl,by omega,by simp [tape_succ,run],(tape_zero a).symm⟩

theorem budget_run {a n r : ℕ} {w : Word}
    (h : (run r ++ w).Sublist (tape a n)) :
    ∃ b c, n = b+c ∧ 0 < b ∧ r ≤ a*b ∧ w.Sublist (tape a c) := by
  rw [run,List.append_assoc] at h
  obtain ⟨x,y,e,u,v⟩ := split_match (w := w) (d := one) h
  obtain ⟨b,c,rfl,p,g,rfl⟩ := tape_split e.symm
  have h' := List.sublist_append_of_sublist_left (l₂ := [one]) u
  rw [g,List.replicate_sublist_iff,tape_zeros] at h'
  exact ⟨b,c,rfl,p,h',v⟩

theorem binary_cases {w : Word} {a n : ℕ} (h : w.Sublist (tape a n)) :
    (∃ r, w = List.replicate r zero) ∨ (∃ r s, w = run r ++ s) := by
  have p (x : Letter) (z : x ∈ w) := tape_mem (h.subset z)
  clear h
  induction w with
  | nil => exact Or.inl ⟨0,rfl⟩
  | cons b w ih =>
    rcases p b (by simp) with rfl|rfl
    · rcases ih (fun x z => p x (by simp [z])) with ⟨r,rfl⟩|⟨r,s,rfl⟩
      · exact Or.inl ⟨r+1,by rw [List.replicate_succ]⟩
      exact Or.inr ⟨r+1,s,by simp [run,List.replicate_succ]⟩
    exact Or.inr ⟨0,w,rfl⟩

end BinaryPad
