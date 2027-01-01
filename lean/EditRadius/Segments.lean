module

public import EditRadius.Slices

@[expose] public noncomputable section

namespace EditRadius

open Finset

private theorem endpoint_bdd (W : Word) (r a : ℕ) :
    BddAbove {b : ℕ | b ≤ W.length ∧ (shortPeriods W r a b).Nonempty} :=
  ⟨W.length, fun _ hb => hb.1⟩

private theorem farthest_spec {W : Word} {a : ℕ} (r : ℕ) (ha : a ≤ W.length) :
    farthest W r a ≤ W.length ∧ (shortPeriods W r a (farthest W r a)).Nonempty := by
  have one : 1 ∈ shortPeriods W r a a := by simp [shortPeriods, D, windowPeriod]
  refine Nat.sSup_mem ?_ (endpoint_bdd W r a)
  exact ⟨a, ha, 1, one⟩

private theorem B_pos (r : ℕ) : 0 < B r := by
  unfold B D
  positivity

private theorem edge_floor (W : Word) (r k : ℕ) :
    min W.length (edge W r k + B r) ≤ edge W r (k+1) := by
  rw [edge]
  exact le_max_left ..

theorem edge_le (W : Word) (r k : ℕ) : edge W r k ≤ W.length := by
  induction k with
  | zero => exact Nat.zero_le _
  | succ k ih =>
    rw [edge]
    exact max_le (min_le_left ..) (farthest_spec r ih).1

theorem edge_mono (W : Word) (r : ℕ) : Monotone (edge W r) := by
  apply monotone_nat_of_le_succ
  intro k
  exact (le_min (edge_le W r k) (Nat.le_add_right _ _)).trans (edge_floor W r k)

/-- **Lemma 3** (`lem:partition`). The greedy partition reaches the end of the anchor. -/
theorem edge_last (W : Word) (r : ℕ) : edge W r (finalSeg W r + 1) = W.length := by
  have grows (n : ℕ) : min W.length n ≤ edge W r n := by
    induction n with
    | zero => simp
    | succ n ih =>
      have := edge_floor W r n
      have := B_pos r
      omega
  have last : edge W r (W.length+1) = W.length := by
    have := grows (W.length+1)
    have := edge_le W r (W.length+1)
    omega
  exact Nat.sInf_mem (s := {k | edge W r (k+1) = W.length}) ⟨W.length, last⟩

private theorem edge_before {W : Word} {r k : ℕ} (h : k < finalSeg W r) :
    edge W r (k+1) < W.length := by
  refine lt_of_le_of_ne (edge_le ..) fun eq => h.not_ge ?_
  exact Nat.sInf_le (s := {j | edge W r (j+1) = W.length}) eq

/-- **Lemma 3** (`lem:partition`). Every nonfinal segment has at least the base length. -/
theorem edge_step {W : Word} {r k : ℕ} (h : k < finalSeg W r) :
    edge W r k + B r ≤ edge W r (k+1) := by
  have := edge_floor W r k
  have := edge_before h
  omega

theorem edge_final_pos {W : Word} {r k : ℕ} (h : k < finalSeg W r) :
    edge W r (k+1) < edge W r (k+2) := by
  exact (lt_min (edge_before h) (Nat.lt_add_of_pos_right (B_pos r))).trans_le
    (edge_floor W r (k+1))

/-- **Lemma 3** (`lem:partition`). Adjacent segments taken together have no short period. -/
theorem edge_pair {W : Word} {r k : ℕ} (h : k < finalSeg W r) :
    ∀ p, 0 < p → p ≤ D r →
      ¬windowPeriod (glyph W) (edge W r k) (edge W r (k+2)-edge W r k) p := by
  intro p hp hd per
  have far : edge W r (k+2) ≤ farthest W r (edge W r k) :=
    le_csSup (endpoint_bdd W r (edge W r k)) ⟨edge_le .., p, hp, hd, per⟩
  apply (edge_final_pos h).not_ge
  exact far.trans (by rw [edge]; exact le_max_right ..)

/-- **Lemma 3** (`lem:partition`). A segment longer than the base length has the selected short period. -/
theorem cycle_spec {W : Word} {r k : ℕ} (h : edge W r k + B r < edge W r (k+1)) :
    cycleLen W r k ∈ shortPeriods W r (edge W r k) (edge W r (k+1)) := by
  have eq : edge W r (k+1) = farthest W r (edge W r k) := by
    rw [edge] at h ⊢
    omega
  unfold cycleLen
  rw [eq]
  exact Nat.sInf_mem (farthest_spec r (edge_le W r k)).2

end EditRadius
