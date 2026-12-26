module

public import RowBarrier.Defs

@[expose] public section
namespace RowBarrier

open Finset

variable {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]

lemma filter_card_partition {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (P : ι → Prop) [DecidablePred P] :
    (s.filter P).card + (s.filter (fun i => ¬ P i)).card = s.card := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    by_cases hp : P i <;> simp [Finset.filter_insert, hi, hp] <;> omega

lemma sum_ite_card {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (P : ι → Prop) [DecidablePred P] (u v : ℚ) :
    (∑ i ∈ s, if P i then u else v) =
      ((s.filter P).card : ℚ) * u + ((s.filter (fun i => ¬ P i)).card : ℚ) * v := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    by_cases hp : P i
    · simp [Finset.filter_insert, hi, hp, ih]
      <;> ring
    · simp [Finset.filter_insert, hi, hp, ih]
      <;> ring

lemma pairs_card (α β : Type*) [Fintype α] [Fintype β] :
    (pairs α β).card = Fintype.card α * Fintype.card β := by
  simp [pairs]

theorem score_eq_counts (g d : ℚ) (a : α → ℕ) (b : β → ℕ) :
    score g d a b = countScore g d a b := by
  have hpart := filter_card_partition (pairs α β) (fun z => a z.1 = b z.2)
  have hpartQ : (((pairs α β).filter (fun z => a z.1 = b z.2)).card : ℚ) +
      (((pairs α β).filter (fun z => ¬ a z.1 = b z.2)).card : ℚ) =
        (Fintype.card α : ℚ) * (Fintype.card β : ℚ) := by
    exact_mod_cast (hpart.trans (pairs_card α β))
  have hrest : (((pairs α β).filter (fun z => ¬ a z.1 = b z.2)).card : ℚ) =
      (Fintype.card α : ℚ) * (Fintype.card β : ℚ) -
        (((pairs α β).filter (fun z => a z.1 = b z.2)).card : ℚ) := by linarith
  unfold score
  rw [sum_ite_card, sum_ite_card, sum_ite_card]
  unfold countScore separated matched
  push_cast
  rw [hrest]
  ring

lemma fixed_moved_card (a : α → ℕ) (c : ℕ) :
    (fixed a c).card + (moved a c).card = Fintype.card α := by
  simpa [fixed, moved] using filter_card_partition (Finset.univ : Finset α) (fun i => a i = c)

lemma moved_fixed_disjoint (a : α → ℕ) (c : ℕ) :
    Disjoint (moved a c) (fixed a c) := by
  apply Finset.disjoint_left.mpr
  intro i hi hj
  exact (Finset.mem_filter.mp hi).2 (Finset.mem_filter.mp hj).2

theorem separation_lower (a : α → ℕ) (c : ℕ) :
    2 * (moved a c).card * (fixed a c).card ≤ (separated a).card := by
  have hd : Disjoint ((moved a c) ×ˢ (fixed a c))
      ((fixed a c) ×ˢ (moved a c)) := by
    apply Finset.disjoint_left.mpr
    intro z hz hz'
    exact Finset.disjoint_left.mp (moved_fixed_disjoint a c)
      (Finset.mem_product.mp hz).1 (Finset.mem_product.mp hz').1
  have hs : (moved a c) ×ˢ (fixed a c) ∪ (fixed a c) ×ˢ (moved a c) ⊆
      separated a := by
    intro z hz
    refine Finset.mem_filter.mpr ⟨by simp [pairs], ?_⟩
    rcases Finset.mem_union.mp hz with hz | hz
    · obtain ⟨hi, hj⟩ := Finset.mem_product.mp hz
      have hi' := (Finset.mem_filter.mp hi).2
      have hj' := (Finset.mem_filter.mp hj).2
      intro heq
      exact hi' (heq.trans hj')
    · obtain ⟨hi, hj⟩ := Finset.mem_product.mp hz
      have hi' := (Finset.mem_filter.mp hi).2
      have hj' := (Finset.mem_filter.mp hj).2
      intro heq
      exact hj' (heq.symm.trans hi')
  have hc := Finset.card_le_card hs
  rw [Finset.card_union_of_disjoint hd, Finset.card_product, Finset.card_product] at hc
  nlinarith

theorem matching_upper (a : α → ℕ) (b : β → ℕ) (c e : ℕ) (hce : c ≠ e) :
    (matched a b).card ≤
      (moved a c).card * Fintype.card β + (fixed a c).card * (moved b e).card := by
  have hd : Disjoint ((moved a c) ×ˢ (Finset.univ : Finset β))
      ((fixed a c) ×ˢ (moved b e)) := by
    apply Finset.disjoint_left.mpr
    intro z hz hz'
    exact Finset.disjoint_left.mp (moved_fixed_disjoint a c)
      (Finset.mem_product.mp hz).1 (Finset.mem_product.mp hz').1
  have hs : matched a b ⊆
      (moved a c) ×ˢ (Finset.univ : Finset β) ∪ (fixed a c) ×ˢ (moved b e) := by
    intro z hz
    have hab := (Finset.mem_filter.mp hz).2
    by_cases hc : a z.1 = c
    · apply Finset.mem_union_right
      apply Finset.mem_product.mpr
      refine ⟨by simp [fixed, hc], ?_⟩
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      intro he
      exact hce (hc.symm.trans (hab.trans he))
    · apply Finset.mem_union_left
      exact Finset.mem_product.mpr ⟨by simp [moved, hc], Finset.mem_univ _⟩
  have hc := Finset.card_le_card hs
  simpa [Finset.card_union_of_disjoint hd, Finset.card_product] using hc

lemma matched_le_all (a : α → ℕ) (b : β → ℕ) :
    (matched a b).card ≤ Fintype.card α * Fintype.card β := by
  simpa [pairs_card, matched] using
    Finset.card_le_card (Finset.filter_subset (fun z => a z.1 = b z.2) (pairs α β))

lemma separated_constant (c : ℕ) : separated (fun _ : α => c) = ∅ := by
  simp [separated]

lemma matched_constant (c e : ℕ) (hce : c ≠ e) :
    matched (fun _ : α => c) (fun _ : β => e) = ∅ := by
  simp [matched, hce]

lemma matched_joined (c : ℕ) :
    matched (fun _ : α => c) (fun _ : β => c) = pairs α β := by
  simp [matched]

theorem score_base (g d : ℚ) (c e : ℕ) (hce : c ≠ e) :
    score g d (fun _ : α => c) (fun _ : β => e) =
      baseline g (Fintype.card α) (Fintype.card β) := by
  rw [score_eq_counts]
  simp [countScore, separated_constant, matched_constant c e hce, baseline]

theorem score_joined (g d : ℚ) (c : ℕ) :
    score g d (fun _ : α => c) (fun _ : β => c) =
      d * (Fintype.card α : ℚ) * (Fintype.card β : ℚ) := by
  rw [score_eq_counts]
  simp [countScore, separated_constant, matched_joined, pairs_card]
  ring

theorem metric_triangle (g d : ℚ) (hg : 0 ≤ g) (hd : 0 ≤ d) (hdg : d ≤ 2 * g)
    (x y z : Letter) : symbolCost g d x z ≤ symbolCost g d x y + symbolCost g d y z := by
  cases x <;> cases y <;> cases z <;> simp [symbolCost] <;> linarith

theorem metric_positive (g d : ℚ) (hg : 0 < g) (hd : 0 < d)
    (x y : Letter) (hxy : x ≠ y) : 0 < symbolCost g d x y := by
  cases x <;> cases y <;> simp_all [symbolCost]

theorem metric_symmetric (g d : ℚ) (x y : Letter) :
    symbolCost g d x y = symbolCost g d y x := by
  cases x <;> cases y <;> rfl

theorem metric_zero_iff (g d : ℚ) (hg : 0 < g) (hd : 0 < d) (x y : Letter) :
    symbolCost g d x y = 0 ↔ x = y := by
  cases x <;> cases y <;> simp [symbolCost, ne_of_gt hg, ne_of_gt hd]

end RowBarrier
