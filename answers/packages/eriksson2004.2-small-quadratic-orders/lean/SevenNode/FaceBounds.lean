module

public import SevenNode.BinaryWitness

@[expose] public section

open Finset
open scoped BigOperators

namespace SevenNode

def faceGrade (k j : ℕ) : Grade := ![18 - 2 * k, 0, 2 * k - j, j]

def upper (k : ℕ) : ℕ :=
  match k with
  | 0 | 1 => 0
  | 2 => 3
  | 3 => 4
  | 4 => 5
  | 5 => 8
  | 6 => 11
  | 7 => 12
  | 8 => 15
  | _ => 18

private def skeletonParents : Fin 8 → Fin 9 := ![0, 0, 2, 2, 3, 3, 4, 4]

private def skeleton (s : LargerState) (i : Fin 9) : Fin 2 := s (i.castLE (by decide))

private def internalCount (s : Fin 9 → Fin 2) : ℕ := ∑ i : Fin 9, (s i).val

private def leafParents : Fin 5 → Fin 9 := ![1, 5, 6, 7, 8]

private def leafBudget (s : Fin 9 → Fin 2) : ℕ := 2 * ∑ i : Fin 5, (s (leafParents i)).val

set_option maxRecDepth 100000 in
set_option maxHeartbeats 24000000 in
private theorem skeleton_table :
    ∀ s : Fin 9 → Fin 2,
      (∀ e : Fin 8, (s e.succ).val ≤ (s (skeletonParents e)).val) →
      internalCount s ≤ 9 ∧
        internalCount s - (s 0).val + leafBudget s ≤ upper (internalCount s) := by
  decide

private theorem increasing_forbidden (a b : Fin 2)
    (h : 2 * a.val + b.val ≠ 1) : b.val ≤ a.val := by
  fin_cases a <;> fin_cases b <;> norm_num at h <;> norm_num

private theorem edge_counts (a b : Fin 2) (h : b.val ≤ a.val) :
    ((if 2 * a.val + b.val = 0 then 1 else 0) + a.val = 1) ∧
    ((if 2 * a.val + b.val = 2 then 1 else 0) + b.val = a.val) ∧
    ((if 2 * a.val + b.val = 3 then 1 else 0) = b.val) := by
  fin_cases a <;> fin_cases b <;> norm_num at h <;> norm_num

private theorem face_edges (s : LargerState) (h : largerColumn s 1 = 0) :
    ∀ e : Fin 18, (s e.succ).val ≤ (s (largerParents e)).val := by
  intro e
  apply increasing_forbidden
  intro he
  have hm : e ∈ univ.filter (fun x : Fin 18 => 2 * (s (largerParents x)).val + (s x.succ).val = 1) :=
    mem_filter.mpr ⟨mem_univ _, he⟩
  have hn := card_pos.mpr ⟨e, hm⟩
  change 0 < largerColumn s 1 at hn
  omega

private theorem parent_count (s : LargerState) :
    ∑ e : Fin 18, (s (largerParents e)).val = 2 * internalCount (skeleton s) := by
  simp [internalCount, skeleton, largerParents, Fin.sum_univ_succ]
  omega

set_option maxHeartbeats 4000000 in
private theorem leaf_count_le (s : LargerState)
    (hs : ∀ e : Fin 18, (s e.succ).val ≤ (s (largerParents e)).val) :
    (∑ e : Fin 18, (s e.succ).val) ≤
      internalCount (skeleton s) - (s 0).val + leafBudget (skeleton s) := by
  have h0 := hs 8
  have h1 := hs 9
  have h2 := hs 10
  have h3 := hs 11
  have h4 := hs 12
  have h5 := hs 13
  have h6 := hs 14
  have h7 := hs 15
  have h8 := hs 16
  have h9 := hs 17
  change (s 9).val ≤ (s 1).val at h0
  change (s 10).val ≤ (s 1).val at h1
  change (s 11).val ≤ (s 5).val at h2
  change (s 12).val ≤ (s 5).val at h3
  change (s 13).val ≤ (s 6).val at h4
  change (s 14).val ≤ (s 6).val at h5
  change (s 15).val ≤ (s 7).val at h6
  change (s 16).val ≤ (s 7).val at h7
  change (s 17).val ≤ (s 8).val at h8
  change (s 18).val ≤ (s 8).val at h9
  simp [internalCount, skeleton, leafBudget, leafParents, Fin.sum_univ_succ]
  omega

theorem larger_face_bounds (s : LargerState) (h : largerColumn s 1 = 0) :
    ∃ k j, k ≤ 9 ∧ j ≤ upper k ∧ j ≤ 2 * k ∧ largerColumn s = faceGrade k j := by
  let k := internalCount (skeleton s)
  let j := ∑ e : Fin 18, (s e.succ).val
  have hs := face_edges s h
  have hi : ∀ e : Fin 8, ((skeleton s) e.succ).val ≤ ((skeleton s) (skeletonParents e)).val := by
    intro e
    fin_cases e
    · exact hs 0
    · exact hs 1
    · exact hs 2
    · exact hs 3
    · exact hs 4
    · exact hs 5
    · exact hs 6
    · exact hs 7
  obtain ⟨hk, hupper⟩ := skeleton_table (skeleton s) hi
  have hj : j ≤ upper k := (leaf_count_le s hs).trans hupper
  have hcol₀ : largerColumn s 0 + 2 * k = 18 := by
    unfold largerColumn
    rw [card_filter, ← parent_count s, ← sum_add_distrib]
    rw [show (∑ x : Fin 18, ((if 2 * (s (largerParents x)).val + (s x.succ).val =
          (0 : Fin 4).val then 1 else 0) + (s (largerParents x)).val)) = ∑ _ : Fin 18, (1 : ℕ) from
        sum_congr rfl (fun e _ => (edge_counts _ _ (hs e)).1)]
    simp
  have hcol₂ : largerColumn s 2 + j = 2 * k := by
    unfold largerColumn
    rw [card_filter, ← parent_count s]
    dsimp [j]
    rw [← sum_add_distrib]
    exact sum_congr rfl (fun e _ => (edge_counts _ _ (hs e)).2.1)
  have hcol₃ : largerColumn s 3 = j := by
    unfold largerColumn
    rw [card_filter]
    exact sum_congr rfl (fun e _ => (edge_counts _ _ (hs e)).2.2)
  refine ⟨k, j, hk, hj, by omega, ?_⟩
  funext x
  fin_cases x
  · exact Nat.sub_eq_of_eq_add hcol₀.symm |>.symm
  · exact h
  · exact Nat.sub_eq_of_eq_add hcol₂.symm |>.symm
  · exact hcol₃

end SevenNode
