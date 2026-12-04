module

public import WidthExtrema.Main
import all WidthExtrema.Defs

public noncomputable section
namespace WidthExtrema
open scoped BigOperators

private theorem kids_len_aux (nodes : List Tree)
    (h : ∀ u ∈ nodes, u.kids.length = 0 ∨ u.kids.length = 2) :
    (nodes.flatMap Tree.kids).length = 2 * (nodes.filter (fun u => !(u.kids.isEmpty))).length := by
  induction nodes with
  | nil => simp
  | cons u nodes ih =>
      have htail := ih (fun v hv => h v (List.mem_cons_of_mem _ hv))
      rcases h u (by simp) with h0 | h2
      · have hz : u.kids = [] := List.length_eq_zero_iff.mp h0
        simp [hz, htail]
      · have hn : u.kids ≠ [] := fun he => by simp [he] at h2
        have hb : u.kids.isEmpty = false := List.isEmpty_eq_false_iff.mpr hn
        simp [hb, h2, htail, Nat.mul_add, Nat.add_comm]

theorem binary_width_succ (t : Tree) (ht : t.Binary) (d : ℕ) :
    t.width (d+1) = 2 * t.forks d := by
  exact kids_len_aux (t.levelNodes d) (ht d)

theorem binary_signed_jump (t : Tree) (ht : t.Binary) (d : ℕ) :
    (t.width (d+2) : ℤ) - t.width (d+1) = 2 * ((t.forks (d+1) : ℤ) - t.forks d) := by
  rw [binary_width_succ t ht, binary_width_succ t ht]
  push_cast
  ring

theorem forks_le_width (t : Tree) (d : ℕ) : t.forks d ≤ t.width d :=
  List.length_filter_le _ _

theorem binary_forks_succ_le (t : Tree) (ht : t.Binary) (d : ℕ) :
    t.forks (d+1) ≤ 2*t.forks d := by
  rw [← binary_width_succ t ht]
  exact forks_le_width _ _

theorem binary_forks_le_ancestors (t : Tree) (ht : t.Binary) (d j : ℕ) :
    t.forks (d+j) ≤ 2^j * t.forks d := by
  induction j with
  | zero => simp
  | succ j ih =>
      simpa [Nat.pow_succ, Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm, Nat.add_assoc] using
        (binary_forks_succ_le t ht (d+j)).trans (Nat.mul_le_mul_left 2 ih)

private theorem partition_nodes (nodes : List Tree) :
    (nodes.filter (fun u => u.kids.isEmpty)).length +
      (nodes.filter (fun u => !(u.kids.isEmpty))).length = nodes.length := by
  induction nodes with
  | nil => simp
  | cons u nodes ih =>
      cases h : u.kids.isEmpty <;> simp [h, ← ih, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]

theorem binary_leaves_eq_forks (t : Tree) (ht : t.Binary) :
    t.leaves = 1 + ∑ d ∈ Finset.range (sizeOf t+1), t.forks d := by
  have hp : ∀ d, ((t.levelNodes d).filter (fun u => u.kids.isEmpty)).length + t.forks d = t.width d :=
    fun d => partition_nodes (t.levelNodes d)
  let D := sizeOf t+1
  have hz := width_eq_zero_of_sizeOf_lt t D (by dsimp [D]; omega)
  have hw : ∑ d ∈ Finset.range D, t.width (d+1) = 2 * ∑ d ∈ Finset.range D, t.forks d := by
    simp_rw [binary_width_succ t ht, Finset.mul_sum]
  have hsum : ∑ d ∈ Finset.range D, t.width d =
      1 + ∑ d ∈ Finset.range D, t.width (d+1) := by
    have h := Finset.sum_range_succ' (f := t.width) D
    rw [Finset.sum_range_succ, hz] at h
    have h0 : t.width 0 = 1 := rfl
    omega
  have hsum' : t.leaves + (∑ d ∈ Finset.range D, t.forks d) =
      ∑ d ∈ Finset.range D, t.width d := by
    unfold Tree.leaves
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun d _ => hp d)
  rw [hsum, hw] at hsum'
  change t.leaves = 1 + ∑ d ∈ Finset.range D, t.forks d
  omega

end WidthExtrema
