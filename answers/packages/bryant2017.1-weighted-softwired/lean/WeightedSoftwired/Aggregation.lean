import WeightedSoftwired.Defs

/-! A finite quotient theorem for aggregating switching probabilities by displayed tree.
The pushforward rule itself is standard probability; the multiplicity bound quantifies the
error from replacing a tree's total probability by its largest individual switching weight. -/

noncomputable section

namespace WeightedSoftwired

open scoped BigOperators

theorem treeWeight_nonneg {α β : Type*} [DecidableEq β] (Ω : Finset α)
    (d : α → β) (w : α → ℝ) (hn : ∀ a ∈ Ω, 0 ≤ w a) (t : β) :
    0 ≤ treeWeight Ω d w t := by
  exact Finset.sum_nonneg fun a ha => hn a (Finset.mem_filter.mp ha).1

theorem treeWeight_ge {α β : Type*} [DecidableEq β] (Ω : Finset α)
    (d : α → β) (w : α → ℝ) (hn : ∀ a ∈ Ω, 0 ≤ w a) (a : α) (ha : a ∈ Ω) :
    w a ≤ treeWeight Ω d w (d a) := by
  apply Finset.single_le_sum
  · intro b hb
    exact hn b (Finset.mem_filter.mp hb).1
  · simp [fibre, ha]

theorem treeWeight_total {α β : Type*} [DecidableEq β] (Ω : Finset α)
    (d : α → β) (w : α → ℝ) :
    (∑ t ∈ Ω.image d, treeWeight Ω d w t) = ∑ a ∈ Ω, w a := by
  classical
  unfold treeWeight fibre
  simp_rw [Finset.sum_filter]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a ha
  simp [Finset.mem_image_of_mem d ha]

theorem tree_value_sum {α β : Type*} [DecidableEq β] (Ω : Finset α)
    (d : α → β) (w : α → ℝ) (v : β → ℝ) (t : β) :
    treeWeight Ω d w t * v t = ∑ a ∈ fibre Ω d t, w a * v (d a) := by
  rw [treeWeight, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro a ha
  rw [(Finset.mem_filter.mp ha).2]

theorem fibre_value_bound {α β : Type*} [DecidableEq β] (Ω : Finset α)
    (d : α → β) (w : α → ℝ) (v : β → ℝ) (t : β) (V : ℝ) (M : ℕ)
    (hV : 0 ≤ V) (hcard : (fibre Ω d t).card ≤ M)
    (hbound : ∀ a ∈ Ω, w a * v (d a) ≤ V) :
    treeWeight Ω d w t * v t ≤ (M : ℝ) * V := by
  rw [tree_value_sum]
  calc
    (∑ a ∈ fibre Ω d t, w a * v (d a)) ≤ ∑ _a ∈ fibre Ω d t, V := by
      apply Finset.sum_le_sum
      intro a ha
      exact hbound a (Finset.mem_filter.mp ha).1
    _ = ((fibre Ω d t).card : ℝ) * V := by simp
    _ ≤ (M : ℝ) * V := mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) hV

/-- L_switch ≤ L_tree ≤ M L_switch when no tree has more than M switchings.
The bound is about maximum-over-tree profiling, not marginal mixture likelihood. -/
theorem aggregation_bound {α β : Type*} [DecidableEq β] (Ω : Finset α)
    (d : α → β) (w : α → ℝ) (v : β → ℝ) (M : ℕ)
    (hn : ∀ a ∈ Ω, 0 ≤ w a) (hv : ∀ t ∈ Ω.image d, 0 ≤ v t)
    (hcard : ∀ t ∈ Ω.image d, (fibre Ω d t).card ≤ M)
    (a : α) (t : β)
    (ha : Best Ω (fun b => w b * v (d b)) a)
    (ht : Best (Ω.image d) (fun u => treeWeight Ω d w u * v u) t) :
    w a * v (d a) ≤ treeWeight Ω d w t * v t ∧
      treeWeight Ω d w t * v t ≤ (M : ℝ) * (w a * v (d a)) := by
  have himage : d a ∈ Ω.image d := Finset.mem_image_of_mem d ha.1
  constructor
  · calc
      w a * v (d a) ≤ treeWeight Ω d w (d a) * v (d a) :=
        mul_le_mul_of_nonneg_right (treeWeight_ge Ω d w hn a ha.1) (hv (d a) himage)
      _ ≤ treeWeight Ω d w t * v t := ht.2 (d a) himage
  · exact fibre_value_bound Ω d w v t (w a * v (d a)) M
      (mul_nonneg (hn a ha.1) (hv (d a) himage)) (hcard t ht.1) ha.2

/-- Sharpness in the unrestricted finite-quotient class, with normalized strictly positive
weights. No claim that every multiplicity is realized by every network class is made. -/
theorem constant_fibre_sharp (M : ℕ) (hM : 0 < M) :
    treeWeight (Finset.univ : Finset (Fin M)) (fun _ => ())
      (fun _ => 1 / (M : ℝ)) () = 1 ∧
      (M : ℝ) * (1 / (M : ℝ)) = 1 := by
  have hMr : (M : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hM)
  simp [treeWeight, fibre, nsmul_eq_mul, hMr]

end WeightedSoftwired
