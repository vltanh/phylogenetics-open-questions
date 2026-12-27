module
public import TraceCost.Defs
import Mathlib.Tactic
@[expose] public noncomputable section
namespace TraceCost
open Finset
open scoped Classical

variable {α : Type}

theorem lower {A B : List α} {c n : ℕ} (d : Script flat linearFee A B c n) :
    price A.length B.length ≤ c := by
  induction d with
  | done => simp [price]
  | pair a b _ h =>
    simp only [List.length_cons,flat,zero_add]
    simpa [price,diff] using h
  | del X _ _ h =>
    simp only [List.length_append]
    unfold price diff linearFee at *
    split_ifs at * <;> omega
  | ins X _ _ h =>
    simp only [List.length_append]
    unfold price diff linearFee at *
    split_ifs at * <;> omega

theorem attain (A B : List α) :
    ∃ n, Script flat linearFee A B (price A.length B.length) n := by
  induction A generalizing B with
  | nil =>
    by_cases h : B = []
    · subst B
      exact ⟨_,.done⟩
    · have len := List.length_pos_of_ne_nil h
      exact ⟨1, by simpa [price,diff,len.ne',Ne.symm len.ne'] using
        (Script.ins (w := flat) (fee := linearFee) B h .done)⟩
  | cons a A ih =>
    cases B with
    | nil =>
      exact ⟨1, by simpa [price,diff] using
        (Script.del (w := flat) (fee := linearFee) (a::A) (by simp) .done)⟩
    | cons b B =>
      obtain ⟨n,hn⟩ := ih B
      exact ⟨n+1, by simpa [flat,price,diff] using Script.pair a b hn⟩

theorem optimum (A B : List α) : Best flat linearFee A B (price A.length B.length) := by
  exact ⟨attain A B,fun _ _ d => lower d⟩

theorem forced {w : α → α → ℕ} {fee : ℕ → ℕ} (pos : ∀ k, 0 < k → 0 < fee k)
    {A B : List α} {c n : ℕ} (d : Script w fee A B c n) (zero : c = 0) :
    n = A.length ∧ n = B.length := by
  induction d with
  | done => simp
  | pair a b _ h =>
    obtain ⟨x,y⟩ := h (by omega)
    simp only [List.length_cons]
    omega
  | del X non _ _ => have := pos _ (List.length_pos_of_ne_nil non); omega
  | ins X non _ _ => have := pos _ (List.length_pos_of_ne_nil non); omega

theorem obstruction {A B : List α} (eq : A.length = B.length) {c n : ℕ}
    (d : Script flat linearFee A B c n) (minimal : Best flat linearFee A B c) :
    c = 0 ∧ n = A.length := by
  obtain ⟨m,h⟩ := attain A B
  have z := minimal.2 _ m h
  simp [price,eq] at z
  exact ⟨z,(forced (by intro k _; simp [linearFee]) d z).1⟩

theorem no_constant (α : Type) (a : α) (C : ℕ) :
    ∃ A B : List α, Best flat linearFee A B 0 ∧
      ∀ n, Script flat linearFee A B 0 n → C < n := by
  let A := List.replicate (C+1) a
  refine ⟨A,A,by simpa [price] using optimum A A,?_⟩
  intro n d
  rw [(forced (by intro k _; simp [linearFee]) d rfl).1]
  simp [A]

end TraceCost
