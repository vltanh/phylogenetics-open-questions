module
public import CaterpillarMetrics.Rank
public noncomputable section

namespace CaterpillarMetrics

open Finset
open scoped BigOperators

private theorem cat_binary (n : ℕ) : binary (cat n) := by
  induction n using Nat.twoStepInduction with
  | zero => trivial
  | one => trivial
  | more n _ hs => exact fork_binary _ _ trivial hs

private theorem cat_leaves (n : ℕ) (hn : 1 ≤ n) : leaves (cat n) = n := by
  induction n using Nat.twoStepInduction with
  | zero => omega
  | one => rfl
  | more n _ hs =>
    rw [cat, leaves_fork, hs (by omega)]
    change 1 + (n+1) = n+2
    omega

private theorem label_count (t : Tree) (ht : binary t) :
    (internalLabels t).length = leaves t - 1 := by
  refine binary_induction (P := fun t => (internalLabels t).length = leaves t-1) (by decide) ?_ t ht
  intro a b ha hb ihA ihB
  have ha₁ := binary_leaves_pos a ha
  have hb₁ := binary_leaves_pos b hb
  simp only [labels_fork, List.length_cons, List.length_append, ihA, ihB, leaves_fork]
  omega

private theorem cherry_label (t : Tree) (ht : binary t) (hn : 2 ≤ leaves t) :
    2 ∈ internalLabels t := by
  revert hn
  refine binary_induction (P := fun t => 2 ≤ leaves t → 2 ∈ internalLabels t) ?_ ?_ t ht
  · simp [leaves]
  · intro a b ha hb ia ib _
    rw [labels_fork, List.mem_cons, List.mem_append]
    by_cases hA : 2 ≤ leaves a
    · exact Or.inr (Or.inl (ia hA))
    by_cases hB : 2 ≤ leaves b
    · exact Or.inr (Or.inr (ib hB))
    have ha₁ := binary_leaves_pos a ha
    have hb₁ := binary_leaves_pos b hb
    rw [binary_one_leaf a ha (by omega), binary_one_leaf b hb (by omega)]
    left
    norm_num [rank_fork, rank]

private theorem sum_occ (t : Tree) (S : Finset ℕ)
    (hS : (internalLabels t).toFinset ⊆ S) :
    (∑ r ∈ S, occ t r) = (internalLabels t).length := by
  rw [← List.sum_toFinset_count_eq_length (internalLabels t)]
  symm
  exact Finset.sum_subset hS fun r _ hr =>
    List.count_eq_zero.mpr (fun h => hr (List.mem_toFinset.mpr h))

private theorem nat_dist_min (a b : ℕ) : Nat.dist a b + 2 * min a b = a + b := by
  unfold Nat.dist
  omega

/-- Every nontrivial binary tree shares its cherry label with the reference,
which lets the distance bound reserve one shared internal position. -/
theorem absolute_cherry_bound (t : Tree) (ht : binary t) (hn : 2 ≤ leaves t) :
    lOne t ≤ 2*(leaves t-2) := by
  let ref := cat (leaves t)
  let S := bin t
  have hs1 : (internalLabels t).toFinset ⊆ S := by
    intro r hr
    simp [S, bin, List.mem_toFinset.mp hr]
  have hs2 : (internalLabels ref).toFinset ⊆ S := by
    intro r hr
    simp [S, bin, ref, List.mem_toFinset.mp hr]
  have htreelen := label_count t ht
  have hrefleaf : leaves ref = leaves t := cat_leaves _ (by omega)
  have hreflen := label_count ref (cat_binary _)
  rw [hrefleaf] at hreflen
  have hchT := cherry_label t ht hn
  have hchR := cherry_label ref (cat_binary _) (by omega)
  have h2mem : 2 ∈ S := hs1 (List.mem_toFinset.mpr hchT)
  have hmin : 1 ≤ min (occ t 2) (occ ref 2) :=
    le_min (List.count_pos_iff.mpr hchT) (List.count_pos_iff.mpr hchR)
  have hsummin : 1 ≤ ∑ r ∈ S, min (occ t r) (occ ref r) :=
    hmin.trans (Finset.single_le_sum (f := fun r => min (occ t r) (occ ref r))
      (fun _ _ => Nat.zero_le _) h2mem)
  have identity :
      (∑ r ∈ S, Nat.dist (occ t r) (occ ref r)) +
        2 * (∑ r ∈ S, min (occ t r) (occ ref r)) =
      (∑ r ∈ S, occ t r) + (∑ r ∈ S, occ ref r) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun r _ => nat_dist_min (occ t r) (occ ref r)
  change lOne t + _ = _ at identity
  rw [sum_occ t S hs1, sum_occ ref S hs2, htreelen, hreflen] at identity
  omega

/-- The perfect eight-leaf tree and a distinct tree both attain the cherry
upper bound for absolute histogram distance. -/
theorem tiedEight :
    ∃ t, binary t ∧ leaves t=8 ∧ code t ≠ code (perfect 3) ∧
      lOne t = lOne (perfect 3) ∧
      ∀ u, binary u → leaves u=8 → lOne u ≤ lOne t := by
  let t := fork (perfect 1) (fork (perfect 1) (perfect 2))
  have ht : binary t := fork_binary _ _ (perfect_binary 1)
    (fork_binary _ _ (perfect_binary 1) (perfect_binary 2))
  have hd : code t ≠ code (perfect 3) := by
    simp +decide [t, code, perfect, fork, List.ofFn_succ]
  have hnT : leaves t = 8 := by decide
  have hnP : leaves (perfect 3) = 8 := by norm_num
  have Hcat : internalLabels (cat 8) = [2598062, 2280, 68, 12, 5, 3, 2] := by
    norm_num [cat, labels_fork, rank_fork, rank, internalLabels, Nat.choose_two_right]
  have Ht : internalLabels t = [39, 2, 9, 2, 4, 2, 2] := by
    norm_num [t, perfect, labels_fork, rank_fork, rank, internalLabels, Nat.choose_two_right]
  have Hp : internalLabels (perfect 3) = [11, 4, 2, 2, 4, 2, 2] := by
    norm_num [perfect, labels_fork, rank_fork, rank, internalLabels, Nat.choose_two_right]
  have hl : lOne t = 12 := by
    unfold lOne bin occ
    rw [hnT, Hcat, Ht]
    decide
  have hp : lOne (perfect 3) = 12 := by
    unfold lOne bin occ
    rw [hnP, Hcat, Hp]
    decide
  refine ⟨t, ht, hnT, hd, hl.trans hp.symm, ?_⟩
  intro u hu hn
  have h := absolute_cherry_bound u hu (by omega)
  omega

end CaterpillarMetrics
