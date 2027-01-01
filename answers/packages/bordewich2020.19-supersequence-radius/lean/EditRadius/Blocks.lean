module

public import EditRadius.Model

@[expose] public noncomputable section

namespace EditRadius

open Finset

inductive RunOf {α : Type} (x : α → ℕ) (d : ℕ) : α → α → List α → Prop
  | one (a) : RunOf x d a a [a]
  | step {a b c m} : x a ≤ x b → x b ≤ x a+2*d → RunOf x d b c (b::m) →
      RunOf x d a c (a::b::m)

theorem RunOf.ends {α : Type} {x : α → ℕ} {d : ℕ} {a b : α} {m : List α}
    (h : RunOf x d a b m) : a ∈ m ∧ b ∈ m ∧ (∀ e ∈ m, x a ≤ x e ∧ x e ≤ x b) ∧
      x b ≤ x a + 2*d*m.length := by
  induction h with
  | one a => simp
  | @step a b c m ab gap _ ih =>
    obtain ⟨first, last, bounds, span⟩ := ih
    refine ⟨List.mem_cons_self, List.mem_cons_of_mem a last, ?_, ?_⟩
    · rw [List.forall_mem_cons]
      exact ⟨⟨le_rfl, ab.trans (bounds b first).2⟩,
        fun e he => ⟨ab.trans (bounds e he).1, (bounds e he).2⟩⟩
    rw [List.length_cons, Nat.mul_succ]
    omega

theorem RunOf.dense {α : Type} {x : α → ℕ} {d : ℕ} {a b : α} {m : List α}
    (h : RunOf x d a b m) (i : ℕ) (lo : x a ≤ i+d) (hi : i ≤ x b+d) :
    ∃ e ∈ m, x e ≤ i+d ∧ i ≤ x e+d := by
  induction h with
  | one a => exact ⟨a, List.mem_cons_self, lo, hi⟩
  | @step a b c m _ gap _ ih =>
    by_cases near : i ≤ x a+d
    · exact ⟨a, List.mem_cons_self, lo, near⟩
    obtain ⟨e, he, close⟩ := ih (by omega) hi
    exact ⟨e, List.mem_cons_of_mem a he, close⟩

theorem RunOf.constant {α : Type} {x : α → ℕ} {d : ℕ} {a b : α} {m : List α}
    (h : RunOf x d a b m) (R : α → α → Prop) (rel : m.Pairwise R) (P : α → Prop)
    (step : ∀ e ∈ m, ∀ f ∈ m, R e f → x f ≤ x e+2*d → (P e ↔ P f)) :
    ∀ e ∈ m, P a ↔ P e := by
  induction h with
  | one a => simp
  | @step a b c m _ gap _ ih =>
    obtain ⟨head, tail⟩ := List.pairwise_cons.mp rel
    have link := step a List.mem_cons_self b (List.mem_cons_of_mem a List.mem_cons_self)
      (head b List.mem_cons_self) gap
    have rest := ih tail fun e he f hf =>
      step e (List.mem_cons_of_mem a he) f (List.mem_cons_of_mem a hf)
    exact List.forall_mem_cons.mpr ⟨Iff.rfl, fun e he => link.trans (rest e he)⟩

end EditRadius
