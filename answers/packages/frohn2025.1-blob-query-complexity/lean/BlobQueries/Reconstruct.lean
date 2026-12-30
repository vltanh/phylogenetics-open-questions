module

public import BlobQueries.Assemble
public import Mathlib.Tactic.Ring

@[expose] public section

noncomputable section

namespace BlobQueries.Consensus

open Finset

variable {α H : Type} [DecidableEq α]

variable {F : H → Tree α} {Y A B i j k : Finset α} {P : Finset (Finset α)} {r x : α}
variable {O : QuartetRequest α → Answer}

/-- A telescoping bound that charges only whole queries. -/
theorem cost_step {k q : ℕ} (hk : 2 ≤ k) (hq : 2 * q ≤ 3 * (k - 2)) :
    q + budget k ≤ budget (k + 1) := by
  obtain ⟨u, rfl⟩ := Nat.exists_eq_add_of_le hk
  cases u with
  | zero => simp [budget]; omega
  | succ v =>
    have h1 : (2 + (v + 1) - 3) * (3 * (2 + (v + 1)) - 7) = v * (3 * v + 2) := by
      congr 1 <;> omega
    have h2 : (2 + (v + 1) + 1 - 3) * (3 * (2 + (v + 1) + 1) - 7)
        = (v+1) * (3 * (v+1) + 2) := by congr 1 <;> omega
    unfold budget
    rw [h1, h2]
    rcases Nat.even_or_odd v with ⟨m, hm⟩ | ⟨m, hm⟩ <;>
      rw [hm] at hq ⊢ <;> ring_nf <;> omega

variable [Policy α]

theorem grow_spec [Nonempty H] (hr : r ∈ Y) (hk : 2 ≤ Y.card)
    (ho : Exact F O) (xs : List α) (hxs : xs.Nodup) (hd : ∀ z ∈ xs, z ∉ Y) :
    let R := evalOracle O (grow r xs Y (consensus F Y))
    R.value = consensus F (Y ∪ xs.toFinset) ∧
      (∀ q ∈ R.queries, q.Valid) ∧
      R.queries.length + budget Y.card ≤ budget (Y.card + xs.length) := by
  induction xs generalizing Y with
  | nil => simp [grow, evalOracle]
  | cons x xs ih =>
    obtain ⟨hn, hxs⟩ := List.nodup_cons.mp hxs
    have hx := hd x (.head _)
    obtain ⟨hm, hv, hq⟩ := addLeaf_spec hx hr hk ho
    have hc := card_insert_of_notMem hx
    have hd' (z) (hz : z ∈ xs) : z ∉ insert x Y := by
      intro h
      rcases mem_insert.mp h with rfl | h
      · exact hn hz
      · exact hd z (.tail _ hz) h
    obtain ⟨hm', hv', hq'⟩ := ih (mem_insert_of_mem hr) (by omega) hxs hd'
    simp only [grow, evalOracle_bind, hm, List.length_append, List.length_cons,
      List.toFinset_cons, hm']
    refine ⟨?_, ?_, ?_⟩
    · congr 1
      ext z
      simp
    · exact fun q hq => (List.mem_append.mp hq).elim (hv q) (hv' q)
    · rw [hc, show Y.card + 1 + xs.length = Y.card + (xs.length + 1) by omega] at hq'
      have h := cost_step hk hq
      omega

/-- `thm:family` The adaptive execution recovers a common split system within the integer budget. -/
theorem reconstruct_spec [Nonempty H] (ho : Exact F O) (r s : α) (xs : List α)
    (hnd : (r :: s :: xs).Nodup) :
    let R := evalOracle O (reconstruct r s xs)
    R.value = consensus F (r :: s :: xs).toFinset ∧
      (∀ q ∈ R.queries, q.Valid) ∧ R.queries.length ≤ budget (xs.length + 2) := by
  simp only [List.nodup_cons, List.mem_cons, not_or] at hnd
  obtain ⟨⟨hrs, hr⟩, hs, hd⟩ := hnd
  have hy := card_pair hrs
  have hx (z) (hz : z ∈ xs) : z ∉ ({r,s} : Finset α) := by
    simp only [mem_insert, mem_singleton, not_or]
    exact ⟨fun e => hr (e ▸ hz), fun e => hs (e ▸ hz)⟩
  rw [reconstruct, seed_consensus F hrs]
  obtain ⟨hm, hv, hq⟩ := grow_spec (mem_insert_self r {s}) hy.ge ho xs hd hx
  rw [hy, Nat.add_comm 2 xs.length] at hq
  refine ⟨hm.trans ?_, hv, le_trans (Nat.le_add_right _ _) hq⟩
  congr 1
  ext z
  simp

end BlobQueries.Consensus
