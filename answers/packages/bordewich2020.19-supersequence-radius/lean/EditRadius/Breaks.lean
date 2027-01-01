module

public import EditRadius.Blocks

@[expose] public noncomputable section

namespace EditRadius

open Finset

theorem first_block {α : Type} {x : α → ℕ} (d : ℕ) {a : α} {v : List α}
    (order : (a::v).Pairwise (fun e f => x e ≤ x f)) :
    ∃ b m u, a::v = m++u ∧ RunOf x d a b m ∧ ∀ e ∈ u, x b + 2*d < x e := by
  induction v generalizing a with
  | nil => exact ⟨a, [a], [], rfl, .one a, by simp⟩
  | cons b v ih =>
    obtain ⟨head, tail⟩ := List.pairwise_cons.mp order
    rcases le_or_gt (x b) (x a+2*d) with near | far
    · obtain ⟨c, m, u, eq, run, sep⟩ := ih tail
      obtain ⟨w, rfl⟩ : ∃ w, m = b::w := by cases run <;> exact ⟨_, rfl⟩
      exact ⟨c, a::b::w, u, congrArg (List.cons a) eq,
        .step (head b List.mem_cons_self) near run, sep⟩
    · refine ⟨a, [a], b::v, rfl, .one a, ?_⟩
      intro e he
      rcases List.mem_cons.mp he with rfl | he
      · exact far
      exact far.trans_le ((List.pairwise_cons.mp tail).1 e he)

theorem find_block {α : Type} {x : α → ℕ} (d : ℕ) {v : List α}
    (order : v.Pairwise (fun e f => x e ≤ x f)) {c : α} (hc : c ∈ v) :
    ∃ a b l m u, v = l++m++u ∧ c ∈ m ∧ RunOf x d a b m ∧
      (∀ e ∈ l, x e + 2*d < x a) ∧ ∀ e ∈ u, x b + 2*d < x e := by
  induction v using WellFounded.induction (measure (fun s : List α => s.length)).wf with
  | h v ih =>
    cases v with
    | nil => simp at hc
    | cons a v =>
      obtain ⟨b, p, t, eq, run, sep⟩ := first_block d order
      rw [eq] at order hc ⊢
      rcases List.mem_append.mp hc with here | later
      · exact ⟨a, b, [], p, t, rfl, here, run, by simp, sep⟩
      have shorter : t.length < (a::v).length := by
        rw [eq, List.length_append]
        exact Nat.lt_add_of_pos_left (List.length_pos_of_mem run.ends.1)
      obtain ⟨a', b', l, m, u, rfl, mem, next, left, right⟩ :=
        ih t shorter (List.pairwise_append.mp order).2.1 later
      refine ⟨a', b', p++l, m, u, by simp [List.append_assoc], mem, next, ?_, right⟩
      intro e he
      rcases List.mem_append.mp he with he | he
      · have le := (run.ends.2.2.1 e he).2
        have gap := sep a' (List.mem_append_left _ (List.mem_append_right _ next.ends.1))
        exact (Nat.add_le_add_right le _).trans_lt gap
      exact left e he

end EditRadius
