module

public import EditRadius.Breaks
public import EditRadius.Coupled

@[expose] public noncomputable section

namespace EditRadius

open Finset

def idx (W : Word) (r : ℕ) (d : Duo) := tile W r d.1

/-- The segment displacement is constant along a run of gaps at most `4*G r`. -/
private theorem run_displacement {W : Word} {r : ℕ} {a b c : Duo} {m : List Duo}
    (run : RunOf (idx W r) (2*G r) a b m) (rel : m.Pairwise (follows W r)) (hc : c ∈ m) :
    ∀ d ∈ m, tile W r d.1 + tile W r c.2 = tile W r d.2 + tile W r c.1 := by
  let P := fun d : Duo => tile W r d.1 + tile W r c.2 = tile W r d.2 + tile W r c.1
  have uniform : ∀ d ∈ m, P a ↔ P d := by
    apply run.constant (follows W r) rel
    intro e _ f _ h gap
    have := gap_segment h
    unfold idx at gap
    unfold P
    omega
  have base : P c := Nat.add_comm _ _
  exact fun d hd => (uniform d hd).mp ((uniform c hc).mpr base)

/-- Lemma `lem:privateblock`. A changed segment belongs to a separated block
whose segment range and exterior margins contain no row event. -/
theorem private_block {W : Word} {r : ℕ} {v : List Duo} {z : List Event} (ok : coupled W r z v)
    (bad : ∃ d ∈ v, tile W r d.1 ≠ tile W r d.2) :
    ∃ l m u a b, v = l++m++u ∧ 0 < m.length ∧ a ≤ b ∧ b ≤ finalSeg W r ∧
      (∀ d ∈ l, idx W r d+G r < a) ∧
      (∀ d ∈ m, a ≤ idx W r d ∧ idx W r d ≤ b) ∧
      (∀ d ∈ u, b+G r < idx W r d) ∧
      (∀ e ∈ z, tile W r e+G r < a ∨ b+G r < tile W r e) := by
  obtain ⟨c, hc, changed⟩ := bad
  have order : v.Pairwise (fun e f => idx W r e ≤ idx W r f) :=
    ok.2.imp (fun h => seg_mono W r h.1)
  obtain ⟨a, b, l, m, u, rfl, inside, run, left, right⟩ := find_block (2*G r) order hc
  obtain ⟨ha, _, span, _⟩ := run.ends
  have sub : m.Sublist (l++m++u) :=
    (List.sublist_append_right l m).trans (List.sublist_append_left _ u)
  have shift := run_displacement run (ok.2.sublist sub) inside
  refine ⟨l, m, u, idx W r a, idx W r b, rfl, List.length_pos_of_mem inside,
    (span a ha).2, seg_le .., ?_, span, ?_, ?_⟩
  · intro d hd
    have := left d hd
    omega
  · intro d hd
    have := right d hd
    omega
  · intro e he
    by_contra! near
    obtain ⟨d, hd, lo, hi⟩ := run.dense (tile W r e) (by omega) (by omega)
    have eq := (ok.1 d (sub.subset hd)).1.group e he lo hi
    have := shift d hd
    omega

end EditRadius
