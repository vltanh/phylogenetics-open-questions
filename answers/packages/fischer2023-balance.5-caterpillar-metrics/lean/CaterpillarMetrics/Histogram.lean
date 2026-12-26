module
public import CaterpillarMetrics.Rank
public noncomputable section

namespace CaterpillarMetrics

open Finset
open scoped BigOperators

private theorem occ_zero_of_not_mem {t : Tree} {r : ℕ} (h : r ∉ internalLabels t) :
    occ t r = 0 := List.count_eq_zero.mpr h

private theorem labels_support_union (a b : Tree) :
    (internalLabels a ++ internalLabels b).toFinset =
      (internalLabels a).toFinset ∪ (internalLabels b).toFinset := by
  ext r
  simp

private theorem sq_over_superset (t : Tree) (support : Finset ℕ)
    (contains : (internalLabels t).toFinset ⊆ support) :
    (∑ r ∈ support, (occ t r)^2) = sq t := by
  symm
  unfold sq
  exact Finset.sum_subset contains fun i _ hi => by
    rw [occ_zero_of_not_mem (fun hm => hi (List.mem_toFinset.mpr hm))]
    norm_num

private def cross (a b : Tree) : ℕ :=
  ∑ r ∈ (internalLabels a).toFinset ∪ (internalLabels b).toFinset, occ a r * occ b r

private theorem sq_fork (a b : Tree) (ha : binary a) (hb : binary b) :
    sq (fork a b) = 1 + sq a + sq b + 2 * cross a b := by
  let r := rank (fork a b)
  let joined := (internalLabels a).toFinset ∪ (internalLabels b).toFinset
  have hnA : r ∉ internalLabels a := fun h =>
    (not_le_of_gt (rank_lt_parent_left a b)) (binary_label_le_rank a ha r h)
  have hnB : r ∉ internalLabels b := fun h =>
    (not_le_of_gt (rank_lt_parent_right a b)) (binary_label_le_rank b hb r h)
  have hn : r ∉ joined := by simp [joined, hnA, hnB]
  have rootCount : occ (fork a b) r = 1 := by
    unfold occ
    rw [labels_fork]
    change List.count r (r :: (internalLabels a ++ internalLabels b)) = 1
    simp only [List.count_cons_self, List.count_append, List.count_eq_zero.mpr hnA,
      List.count_eq_zero.mpr hnB]
  have joinedCount (v : ℕ) (hv : v ∈ joined) :
      occ (fork a b) v = occ a v + occ b v := by
    have hne : v ≠ r := fun h => hn (h ▸ hv)
    unfold occ
    rw [labels_fork]
    change List.count v (r :: (internalLabels a ++ internalLabels b)) = _
    rw [List.count_cons_of_ne (Ne.symm hne), List.count_append]
  change (∑ v ∈ (internalLabels (fork a b)).toFinset, occ (fork a b) v ^ 2) = _
  rw [labels_fork, List.toFinset_cons, labels_support_union]
  change (∑ v ∈ insert r joined, occ (fork a b) v ^ 2) = _
  rw [Finset.sum_insert hn, rootCount]
  have hexpand : (∑ v ∈ joined, occ (fork a b) v ^ 2) =
      (∑ v ∈ joined, ((occ a v)^2+(occ b v)^2+2*(occ a v*occ b v))) := by
    apply Finset.sum_congr rfl
    intro v hv
    rw [joinedCount v hv]
    ring
  rw [hexpand]
  simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [sq_over_superset a joined Finset.subset_union_left,
    sq_over_superset b joined Finset.subset_union_right]
  unfold cross
  dsimp [joined]
  ring

private theorem cross_sq (a b : Tree) : (cross a b)^2 ≤ sq a * sq b := by
  let S := (internalLabels a).toFinset ∪ (internalLabels b).toFinset
  have h := Finset.sum_mul_sq_le_sq_mul_sq S (occ a) (occ b)
  rw [sq_over_superset a S Finset.subset_union_left, sq_over_superset b S Finset.subset_union_right] at h
  exact h

private theorem cross_le_of_sq_bounds (a b : Tree) (ha : binary a) (hb : binary b)
    (ia : 3*sq a+1 ≤ (leaves a)^2) (ib : 3*sq b+1 ≤ (leaves b)^2) :
    3*cross a b+1 ≤ leaves a*leaves b := by
  let x := (leaves a : ℚ)
  let y := (leaves b : ℚ)
  have hx : 0 ≤ x-1 := by
    have h : (1:ℚ) ≤ (leaves a : ℚ) := by exact_mod_cast binary_leaves_pos a ha
    exact sub_nonneg.mpr h
  have hy : 0 ≤ y-1 := by
    have h : (1:ℚ) ≤ (leaves b : ℚ) := by exact_mod_cast binary_leaves_pos b hb
    exact sub_nonneg.mpr h
  have hx₂ : 0 ≤ x^2-1 := by nlinarith
  have hxy : 0 ≤ x*y-1 := by nlinarith [mul_nonneg hx hy]
  have hA : 3*(sq a : ℚ)+1 ≤ x^2 := by dsimp [x]; exact_mod_cast ia
  have hB : 3*(sq b : ℚ)+1 ≤ y^2 := by dsimp [y]; exact_mod_cast ib
  have hC : (cross a b : ℚ)^2 ≤ (sq a : ℚ)*(sq b : ℚ) := by exact_mod_cast cross_sq a b
  have h₂ : (3*(cross a b : ℚ))^2 ≤ (x*y-1)^2 := calc
    _ ≤ (3*(sq a : ℚ))*(3*(sq b : ℚ)) := by nlinarith
    _ ≤ (x^2-1)*(y^2-1) := mul_le_mul (by linarith) (by linarith) (by positivity) hx₂
    _ ≤ _ := by nlinarith [sq_nonneg (x-y)]
  have h₁ := (sq_le_sq₀ (show 0 ≤ 3*(cross a b : ℚ) by positivity) hxy).1 h₂
  suffices h : (3*(cross a b : ℚ)+1) ≤ (leaves a : ℚ)*(leaves b : ℚ) by exact_mod_cast h
  linarith

/-- The squared norm of the internal node-label histogram is bounded by the
quadratic leaf-count bound. -/
theorem multiplicityBound (t : Tree) (ht : binary t) : 3*sq t+1 ≤ (leaves t)^2 := by
  refine binary_induction (P := fun t => 3*sq t+1 ≤ (leaves t)^2) (by decide) ?_ t ht
  intro a b ha hb ia ib
  have hcross := cross_le_of_sq_bounds a b ha hb ia ib
  rw [sq_fork a b ha hb, leaves_fork]
  nlinarith

/-- At a fork, the Cauchy–Schwarz argument bounds the histogram cross term
by the product of the daughter sizes minus one. -/
theorem histogram_cross_bound (a b : Tree) (ha : binary a) (hb : binary b) :
    3 * (∑ r ∈ (internalLabels a).toFinset ∪ (internalLabels b).toFinset,
      occ a r * occ b r) + 1 ≤ leaves a * leaves b :=
  cross_le_of_sq_bounds a b ha hb (multiplicityBound a ha) (multiplicityBound b hb)

/-- A perfect binary tree attains the quadratic histogram multiplicity bound. -/
theorem perfect_multiplicity (h : ℕ) : 3*sq (perfect h)+1 = (leaves (perfect h))^2 := by
  induction h with
  | zero => decide
  | succ h ih =>
      let t := perfect h
      have hcross : cross t t = sq t := by simp [cross, sq, pow_two]
      have hbinary := perfect_binary h
      change 3*sq (fork t t)+1 = (leaves (fork t t))^2
      rw [sq_fork t t hbinary hbinary, hcross, leaves_fork]
      change 3*sq t+1 = (leaves t)^2 at ih
      nlinarith

end CaterpillarMetrics
