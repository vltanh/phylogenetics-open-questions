import Fragmentation.Defs

open scoped BigOperators

/-!
# Residual binary trees and first-coalescence histories

An ordered shape records the positions of distinguishable residual lineages.
`Shape.next` lists cherry contractions with multiplicity: two different
cherries can produce the same unlabelled shape and must still count twice.
The history recursion is the usual binomial shuffle of the histories in
the two child subtrees. The main identity follows from that recursion and
Pascal's identity, without assuming a coalescent lumpability property.

This is a source-reviewed Lean draft. It has not been compiled.
-/

namespace Fragmentation

namespace Shape

@[simp] theorem rank_tip : tip.rank = 0 := rfl
@[simp] theorem rank_fork (l r : Shape) : (fork l r).rank = l.rank + r.rank + 1 := rfl
@[simp] theorem size_tip : tip.size = 1 := rfl
@[simp] theorem hist_tip : tip.hist = 1 := rfl
@[simp] theorem next_tip : tip.next = [] := rfl

@[simp] theorem size_fork (l r : Shape) : (fork l r).size = l.size + r.size := by
  simp only [size, rank]
  omega

theorem size_pos (t : Shape) : 0 < t.size := by
  simp [size]

@[simp] theorem rank_eq_zero_iff (t : Shape) : t.rank = 0 ↔ t = tip := by
  cases t <;> simp [rank]

theorem rank_pos_of_ne {t : Shape} (ht : t ≠ tip) : 0 < t.rank := by
  apply Nat.pos_of_ne_zero
  intro h
  exact ht ((rank_eq_zero_iff t).mp h)

@[simp] theorem size_eq_one_iff (t : Shape) : t.size = 1 ↔ t = tip := by
  simp [size, rank_eq_zero_iff]

/-- The same history recursion written using numbers of leaves. -/
theorem hist_fork (l r : Shape) :
    (fork l r).hist =
      (l.size + r.size - 2).choose (l.size - 1) * l.hist * r.hist := by
  have h : l.size + r.size - 2 = l.rank + r.rank := by
    simp only [size]
    omega
  simp only [hist, h, size, Nat.add_sub_cancel]

/-- Every compatible ranking count is strictly positive. -/
theorem hist_pos (t : Shape) : 0 < t.hist := by
  induction t with
  | tip => exact Nat.zero_lt_one
  | fork l r ihl ihr =>
      exact Nat.mul_pos
        (Nat.mul_pos (Nat.choose_pos (Nat.le_add_right _ _)) ihl) ihr

/-- Every single coalescence reduces the number of internal vertices by one. -/
theorem next_rank {t u : Shape} (hu : u ∈ t.next) : u.rank + 1 = t.rank := by
  induction t generalizing u with
  | tip => simp only [next_tip, List.not_mem_nil] at hu
  | fork l r ihl ihr =>
      change u ∈ (rootNext l r ++ (l.next.map fun v => fork v r)) ++
        (r.next.map fun v => fork l v) at hu
      rcases List.mem_append.mp hu with hleft | hright
      · rcases List.mem_append.mp hleft with hroot | hchild
        · by_cases h : l = tip ∧ r = tip
          · rcases h with ⟨rfl, rfl⟩
            simp [rootNext] at hroot
            subst u
            rfl
          · simp only [rootNext, h, if_false, List.not_mem_nil] at hroot
        · rcases List.mem_map.mp hchild with ⟨v, hv, rfl⟩
          have h := ihl hv
          simp only [rank]
          omega
      · rcases List.mem_map.mp hright with ⟨v, hv, rfl⟩
        have h := ihr hv
        simp only [rank]
        omega

/-- Every single coalescence reduces the number of residual lineages by one. -/
theorem next_size {t u : Shape} (hu : u ∈ t.next) : u.size + 1 = t.size := by
  have h := next_rank hu
  simp only [size]
  omega

private theorem sum_map_congr {α : Type*} (xs : List α) (f g : α → ℕ)
    (h : ∀ x ∈ xs, f x = g x) : (xs.map f).sum = (xs.map g).sum := by
  exact congrArg List.sum (List.map_congr_left h)

private theorem sum_hist_left (l r : Shape) :
    ((l.next.map fun u => fork u r).map hist).sum =
      (l.rank - 1 + r.rank).choose (l.rank - 1) *
        (l.next.map hist).sum * r.hist := by
  rw [List.map_map]
  change (l.next.map fun u => (fork u r).hist).sum = _
  calc
    _ = (l.next.map fun u =>
        (l.rank - 1 + r.rank).choose (l.rank - 1) * u.hist * r.hist).sum := by
      apply sum_map_congr
      intro u hu
      have hrank : u.rank = l.rank - 1 := by
        have h := next_rank hu
        omega
      simp only [hist, hrank]
    _ = _ := by
      rw [List.sum_map_mul_right, List.sum_map_mul_left]

private theorem sum_hist_right (l r : Shape) :
    ((r.next.map fun u => fork l u).map hist).sum =
      (l.rank + (r.rank - 1)).choose l.rank * l.hist *
        (r.next.map hist).sum := by
  rw [List.map_map]
  change (r.next.map fun u => (fork l u).hist).sum = _
  calc
    _ = (r.next.map fun u =>
        ((l.rank + (r.rank - 1)).choose l.rank * l.hist) * u.hist).sum := by
      apply sum_map_congr
      intro u hu
      have hrank : u.rank = r.rank - 1 := by
        have h := next_rank hu
        omega
      simp only [hist, hrank]
    _ = _ := by rw [List.sum_map_mul_left]

private theorem sum_next_fork (l r : Shape) :
    ((fork l r).next.map hist).sum =
      ((rootNext l r).map hist).sum +
        (l.rank - 1 + r.rank).choose (l.rank - 1) *
          (l.next.map hist).sum * r.hist +
        (l.rank + (r.rank - 1)).choose l.rank * l.hist *
          (r.next.map hist).sum := by
  simp only [next, List.map_append, List.sum_append]
  rw [sum_hist_left, sum_hist_right]

private theorem choose_predecessors {m n : ℕ} (hm : 0 < m) (hn : 0 < n) :
    (m - 1 + n).choose (m - 1) + (m + (n - 1)).choose m =
      (m + n).choose m := by
  have h₁ : m - 1 + n = m + n - 1 := by omega
  have h₂ : m + (n - 1) = m + n - 1 := by omega
  rw [h₁, h₂]
  exact (Nat.choose_eq_choose_pred_add (by omega : 0 < m + n) hm).symm

/-- Partition all compatible rankings by their first cherry contraction. -/
theorem hist_next (t : Shape) (ht : t ≠ tip) :
    (t.next.map hist).sum = t.hist := by
  revert ht
  induction t with
  | tip =>
      intro ht
      exact False.elim (ht rfl)
  | fork l r ihl ihr =>
      intro ht
      by_cases hl : l = tip
      · subst l
        by_cases hr : r = tip
        · subst r
          simp [next, rootNext, hist, rank]
        · rw [sum_next_fork]
          simp [rootNext, hr, hist, rank, next, ihr hr]
      · by_cases hr : r = tip
        · subst r
          rw [sum_next_fork]
          simp [rootNext, hl, hist, rank, next, ihl hl]
        · rw [sum_next_fork, ihl hl, ihr hr]
          simp only [rootNext, hl, false_and, if_false, List.map_nil,
            List.sum_nil, Nat.zero_add, hist]
          rw [← Nat.add_mul, ← Nat.add_mul,
            choose_predecessors (rank_pos_of_ne hl) (rank_pos_of_ne hr)]

end Shape
end Fragmentation
