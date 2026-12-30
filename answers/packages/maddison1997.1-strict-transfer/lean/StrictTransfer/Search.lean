module

public import StrictTransfer.SearchDefs
public import StrictTransfer.Routing

@[expose] public section

namespace StrictTransfer.Proof
open Finset

variable {V L : Type*} [PartialOrder V] [DecidableLE V] [DecidableLT V]
    [Fintype V] [Fintype L] [DecidableEq L]
    (leaf : L → V) (root : V) (goal : Finset (Finset L))

theorem hit_spec (ht : TreeOrder V) (k : ℕ) :
    hit leaf root goal k = true ↔ feasible leaf root goal k := by
  unfold hit feasible
  simp only [decide_eq_true_eq]
  exact exists_congr (fun w => recognize_iff w leaf ht root goal)

theorem candidates_spec (ht : TreeOrder V) (b k : ℕ) :
    k ∈ candidates leaf root goal b ↔
      k = b+1 ∨ (k ≤ b ∧ feasible leaf root goal k) := by
  simp only [candidates, mem_insert, mem_filter, mem_range, Nat.lt_succ_iff,
    hit_spec leaf root goal ht]

theorem budget (ht : TreeOrder V) (b m : ℕ) (hm : m ≤ b) :
    best leaf root goal b ≤ m ↔ ∃ k ≤ m, feasible leaf root goal k := by
  constructor
  · intro h
    have a : best leaf root goal b ∈ candidates leaf root goal b :=
      min'_mem _ _
    rcases (candidates_spec leaf root goal ht b _).1 a with h' | ⟨_,e⟩
    · exact False.elim ((Nat.not_succ_le_self b) (h'.ge.trans (h.trans hm)))
    · exact ⟨_,h,e⟩
  · rintro ⟨k,hk,h⟩
    have a := (candidates_spec leaf root goal ht b k).2 (Or.inr ⟨hk.trans hm,h⟩)
    exact le_trans (min'_le _ _ a) hk

theorem best_result (ht : TreeOrder V) (b : ℕ) :
    let m := best leaf root goal b
    (m = b+1 ∧ ∀ k ≤ b, ¬ feasible leaf root goal k) ∨
    (m ≤ b ∧ feasible leaf root goal m ∧ ∀ k, feasible leaf root goal k → m ≤ k) := by
  let m := best leaf root goal b
  have a : m ∈ candidates leaf root goal b := min'_mem _ _
  rcases (candidates_spec leaf root goal ht b _).1 a with h | ⟨hm,e⟩
  · refine Or.inl ⟨h,?_⟩
    intro k hk e
    have r : m ≤ b := (budget leaf root goal ht b b le_rfl).2 ⟨k,hk,e⟩
    exact Nat.not_succ_le_self b (h.ge.trans r)
  · refine Or.inr ⟨hm,e,?_⟩
    intro k hk
    rcases le_total b k with he|he
    · exact hm.trans he
    · exact (budget leaf root goal ht b k he).2 ⟨k,le_rfl,hk⟩

end StrictTransfer.Proof
