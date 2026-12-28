import WeightedAMA.Defs

namespace WeightedAMA

open Finset

variable {n m : ℕ}

private theorem bitDiff_comm (a b : Prop) : bitDiff a b = bitDiff b a := by
  classical
  by_cases ha : a <;> by_cases hb : b <;> simp [bitDiff, ha, hb]

private theorem bitDiff_nonneg (a b : Prop) : 0 ≤ bitDiff a b := by
  classical
  by_cases h : a ↔ b <;> simp [bitDiff, h]

private theorem bitDiff_triangle (a b c : Prop) : bitDiff a c ≤ bitDiff a b + bitDiff b c := by
  classical
  by_cases ha : a <;> by_cases hb : b <;> by_cases hc : c <;> norm_num [bitDiff, ha, hb, hc]

private theorem weighted_triangle {ι : Type*} [Fintype ι] (w : ι → ℝ)
    (a b c : ι → Prop) (nonnegative : ∀ i, 0 ≤ w i) :
    ∑ i, w i * bitDiff (a i) (c i) ≤
      (∑ i, w i * bitDiff (a i) (b i)) + ∑ i, w i * bitDiff (b i) (c i) := by
  rw [← sum_add_distrib]
  refine sum_le_sum fun i _ => ?_
  rw [← mul_add]
  exact mul_le_mul_of_nonneg_left (bitDiff_triangle _ _ _) (nonnegative i)

/-- Nonnegative feature weights define a pseudometric on the alignment space. -/
theorem nonnegative_pseudometric (W : Weights n m) (hW : Nonnegative W) : PseudometricOn W := by
  classical
  refine ⟨fun A _ => by simp [distance, bitDiff], ?_, ?_, ?_⟩
  · intro A B _ _
    simp only [distance]
    rw [show (∑ e, W.matchWeight e * bitDiff (e ∈ A) (e ∈ B)) =
        ∑ e, W.matchWeight e * bitDiff (e ∈ B) (e ∈ A) by exact sum_congr rfl (fun _ _ => by rw [bitDiff_comm])]
    rw [show (∑ i, W.left i * bitDiff (leftGap A i) (leftGap B i)) =
        ∑ i, W.left i * bitDiff (leftGap B i) (leftGap A i) by exact sum_congr rfl (fun _ _ => by rw [bitDiff_comm])]
    rw [show (∑ j, W.right j * bitDiff (rightGap A j) (rightGap B j)) =
        ∑ j, W.right j * bitDiff (rightGap B j) (rightGap A j) by exact sum_congr rfl (fun _ _ => by rw [bitDiff_comm])]
  · intro A B _ _
    unfold distance
    exact div_nonneg (add_nonneg (add_nonneg
      (sum_nonneg fun e _ => mul_nonneg (hW.2.2 e) (bitDiff_nonneg _ _))
      (sum_nonneg fun i _ => mul_nonneg (hW.1 i) (bitDiff_nonneg _ _)))
      (sum_nonneg fun j _ => mul_nonneg (hW.2.1 j) (bitDiff_nonneg _ _))) (by norm_num)
  · intro A B C _ _ _
    have e := weighted_triangle W.matchWeight (· ∈ A) (· ∈ B) (· ∈ C) hW.2.2
    have l := weighted_triangle W.left (leftGap A) (leftGap B) (leftGap C) hW.1
    have r := weighted_triangle W.right (rightGap A) (rightGap B) (rightGap C) hW.2.1
    unfold distance
    linarith

private theorem testSlack (a b c : Prop) :
    (bitDiff a b + bitDiff b c - bitDiff a c) / 2 = bit ((a ↔ c) ∧ ¬ (a ↔ b)) := by
  classical
  by_cases ha : a <;> by_cases hb : b <;> by_cases hc : c <;> norm_num [bitDiff, bit, ha, hb, hc]

private theorem sum_slack {ι : Type*} [Fintype ι] (w : ι → ℝ) (a b c : ι → Prop) :
    ((∑ i, w i * bitDiff (a i) (b i)) + (∑ i, w i * bitDiff (b i) (c i)) -
      (∑ i, w i * bitDiff (a i) (c i))) / 2 =
      ∑ i, w i * bit (((a i) ↔ c i) ∧ ¬ ((a i) ↔ b i)) := by
  rw [← sum_add_distrib, ← sum_sub_distrib, sum_div]
  refine sum_congr rfl fun i _ => ?_
  rw [← testSlack]
  ring

private theorem triangle_slack (W : Weights n m) (A B C : Matching n m) :
    distance W A B + distance W B C - distance W A C =
      (∑ e, W.matchWeight e * bit (((e ∈ A) ↔ e ∈ C) ∧ ¬ ((e ∈ A) ↔ e ∈ B))) +
      (∑ i, W.left i * bit (((leftGap A i) ↔ leftGap C i) ∧ ¬ ((leftGap A i) ↔ leftGap B i))) +
      (∑ j, W.right j * bit (((rightGap A j) ↔ rightGap C j) ∧ ¬ ((rightGap A j) ↔ rightGap B j))) := by
  rw [← sum_slack, ← sum_slack, ← sum_slack]
  unfold distance
  ring

private theorem single_valid (e : Edge n m) : Valid ({e} : Matching n m) := by
  intro a ha b hb neq
  simp only [mem_singleton] at ha hb
  exact (neq (ha.trans hb.symm)).elim

private theorem empty_valid : Valid (∅ : Matching n m) := by
  simp [Valid]

@[simp] theorem leftGap_single (i : Fin n) (j : Fin m) (k : Fin n) :
    leftGap ({(i,j)} : Matching n m) k ↔ k ≠ i := by
  constructor
  · intro h eq
    subst k
    exact h j (mem_singleton.mpr rfl)
  · intro h t ht
    exact h (congrArg Prod.fst (mem_singleton.mp ht))

@[simp] theorem rightGap_single (i : Fin n) (j : Fin m) (k : Fin m) :
    rightGap ({(i,j)} : Matching n m) k ↔ k ≠ j := by
  constructor
  · intro h eq
    subst k
    exact h i (mem_singleton.mpr rfl)
  · intro h t ht
    exact h (congrArg Prod.snd (mem_singleton.mp ht))

private theorem slack_weight_at {ι : Type*} [Fintype ι] [DecidableEq ι]
    (w : ι → ℝ) (i : ι) (p : ι → Prop) (h : ∀ j, p j ↔ j = i) :
    ∑ j, w j * bit (p j) = w i := by
  classical
  rw [sum_eq_single i]
  · simp [bit, (h i).mpr rfl]
  · intro j _ ne; simp [bit, h, ne]
  · simp

private theorem slack_zero {ι : Type*} [Fintype ι] (w : ι → ℝ) (p : ι → Prop)
    (h : ∀ j, ¬ p j) : ∑ j, w j * bit (p j) = 0 := by
  classical
  simp [bit, h]

private theorem test_left (W : Weights n m) (i : Fin n) (j k : Fin m) (ne : j ≠ k) :
    distance W {(i,j)} ∅ + distance W ∅ {(i,k)} - distance W {(i,j)} {(i,k)} = W.left i := by
  classical
  rw [triangle_slack, slack_zero, slack_weight_at W.left i, slack_zero]
  · ring
  · intro t
    simp only [rightGap_single, rightGap, notMem_empty, implies_true]
    by_cases tj : t = j <;> by_cases tk : t = k <;> simp_all
  · intro t
    simp only [leftGap_single, leftGap, notMem_empty, implies_true]
    by_cases ti : t = i <;> simp [ti]
  · intro e
    simp only [mem_singleton, notMem_empty, iff_false]
    by_cases ej : e = (i,j) <;> by_cases ek : e = (i,k) <;> simp_all

private theorem test_right (W : Weights n m) (i k : Fin n) (j : Fin m) (ne : i ≠ k) :
    distance W {(i,j)} ∅ + distance W ∅ {(k,j)} - distance W {(i,j)} {(k,j)} = W.right j := by
  classical
  rw [triangle_slack, slack_zero, slack_zero, slack_weight_at W.right j]
  · ring
  · intro t
    simp only [rightGap_single, rightGap, notMem_empty, implies_true]
    by_cases tj : t = j <;> simp [tj]
  · intro t
    simp only [leftGap_single, leftGap, notMem_empty, implies_true]
    by_cases ti : t = i <;> by_cases tk : t = k <;> simp_all
  · intro e
    simp only [mem_singleton, notMem_empty, iff_false]
    by_cases ei : e = (i,j) <;> by_cases ek : e = (k,j) <;> simp_all

private theorem test_edge (W : Weights n m) (i k : Fin n) (j l : Fin m)
    (il : i ≠ k) (jl : j ≠ l) :
    distance W {(i,l)} {(i,j)} + distance W {(i,j)} {(k,j)} - distance W {(i,l)} {(k,j)} =
      W.matchWeight (i,j) := by
  classical
  rw [triangle_slack, slack_weight_at W.matchWeight (i,j), slack_zero, slack_zero]
  · ring
  · intro t
    simp only [rightGap_single]
    by_cases tj : t = j <;> by_cases tl : t = l <;> simp_all
  · intro t
    simp
  · intro e
    simp only [mem_singleton]
    have h₁ : (i,l) ≠ (i,j) := fun h => jl (congrArg Prod.snd h).symm
    have h₂ : (i,l) ≠ (k,j) := fun h => il (congrArg Prod.fst h)
    have h₃ : (i,j) ≠ (k,j) := fun h => il (congrArg Prod.fst h)
    by_cases x : e = (i,l) <;> by_cases y : e = (i,j) <;> by_cases z : e = (k,j) <;> simp_all

private theorem other_fin {s : ℕ} (enough : 2 ≤ s) (i : Fin s) : ∃ j : Fin s, i ≠ j := by
  let zero : Fin s := ⟨0, by omega⟩
  let one : Fin s := ⟨1, by omega⟩
  by_cases h : i = zero
  · refine ⟨one, ?_⟩
    rw [h]; simp [zero,one]
  · exact ⟨zero, h⟩

/-- Singleton-alignment triangles force each individual weight to be nonnegative. -/
theorem signed_pseudometric_iff (W : Weights n m) (leftSize : 2 ≤ n) (rightSize : 2 ≤ m) :
    PseudometricOn W ↔ Nonnegative W := by
  refine ⟨?_, nonnegative_pseudometric W⟩
  intro h
  let i : Fin n := ⟨0, by omega⟩
  let j : Fin m := ⟨0, by omega⟩
  refine ⟨fun k => ?_, fun l => ?_, fun e => ?_⟩
  · obtain ⟨l, ne⟩ := other_fin rightSize j
    have bound := h.2.2.2 {(k,j)} ∅ {(k,l)} (single_valid _) empty_valid (single_valid _)
    rw [← test_left W k j l ne]
    linarith
  · obtain ⟨k, ne⟩ := other_fin leftSize i
    have bound := h.2.2.2 {(i,l)} ∅ {(k,l)} (single_valid _) empty_valid (single_valid _)
    rw [← test_right W i k l ne]
    linarith
  · obtain ⟨k, ne⟩ := other_fin leftSize e.1
    obtain ⟨l, ne'⟩ := other_fin rightSize e.2
    have bound := h.2.2.2 {(e.1,l)} {(e.1,e.2)} {(k,e.2)} (single_valid _) (single_valid _) (single_valid _)
    rw [show e = (e.1,e.2) by rfl, ← test_edge W e.1 k e.2 l ne ne']
    linarith

/-- An increasing matching cannot use both final residues in different columns. -/
theorem increasing_matching_last_step (A : Matching (n+1) (m+1)) (isValid : Valid A) :
    leftGap A (Fin.last n) ∨ rightGap A (Fin.last m) ∨ (Fin.last n, Fin.last m) ∈ A := by
  classical
  by_contra h
  unfold leftGap rightGap at h
  push_neg at h
  obtain ⟨⟨j, hj⟩, ⟨i,hi⟩, none⟩ := h
  have ne : (Fin.last n,j) ≠ (i,Fin.last m) := by
    intro eq
    exact none ((congrArg (fun l => (Fin.last n,l)) (congrArg Prod.snd eq)) ▸ hj)
  rcases isValid _ hj _ hi ne with hlt | hgt
  · exact (not_lt_of_ge (Fin.le_last _)) hlt.1
  · exact (not_lt_of_ge (Fin.le_last _)) hgt.2

end WeightedAMA
