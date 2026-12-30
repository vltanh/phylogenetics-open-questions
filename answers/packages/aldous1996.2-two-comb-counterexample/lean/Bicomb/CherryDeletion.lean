module

public import Bicomb.TipDeletion

@[expose] public noncomputable section

namespace Bicomb

open scoped Classical

namespace Represents

variable {x : Labels} {h : Hierarchy} {l r : List ℕ}

private def tipPair (l : List ℕ) := (l.take 2).toFinset

private theorem pair_subset (l : List ℕ) : tipPair l ⊆ l.toFinset :=
  fun _ h => List.mem_toFinset.mpr (List.take_subset 2 l (List.mem_toFinset.mp h))

private theorem pair_card (hl : l.Nodup) (hle : 2 ≤ l.length) :
    (tipPair l).card = 2 := by
  rw [tipPair, List.toFinset_card_of_nodup (hl.sublist (List.take_sublist 2 l)), List.length_take,
    min_eq_left hle]

private theorem pair_mem (hr : Represents x h l r) (hle : 2 ≤ l.length) :
    tipPair l ∈ x.powersetCard 2 := by
  refine Finset.mem_powersetCard.mpr ⟨?_, pair_card hr.1 hle⟩
  rw [← hr.2.2.2.1]
  exact (pair_subset _).trans Finset.subset_union_left

/-- Sum over all prescribed pairs that are clades. Each occupied arm of
length at least two contributes once. -/
private theorem sum_cherries (hr : Represents x h l r) (hn : 3 ≤ x.card)
    (f : Labels → ℝ) :
    (∑ c ∈ x.powersetCard 2, if c ∈ h then f c else 0) =
      (if 2 ≤ l.length then f (tipPair l) else 0) +
      (if 2 ≤ r.length then f (tipPair r) else 0) := by
  have each {l r : List ℕ} (hr : Represents x h l r) :
      (∑ c ∈ x.powersetCard 2, if 2 ≤ l.length ∧ tipPair l = c then f c else 0) =
        (if 2 ≤ l.length then f (tipPair l) else 0) := by
    by_cases hl : 2 ≤ l.length
    · simp only [hl, true_and, ↓reduceIte, Finset.sum_ite_eq, pair_mem hr hl]
    · simp [hl]
  rw [← each hr, ← each hr.swap, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro c hc
  have hcard := (Finset.mem_powersetCard.mp hc).2
  have hne : c ≠ l.toFinset ∪ r.toFinset := by
    rw [hr.2.2.2.1]
    intro he
    rw [he] at hcard
    omega
  have char := clade_at_ends l r c (by omega) hne hr.1 hr.2.1
  rw [tree_markedWord, hr.2.2.2.2, hcard] at char
  have hd : ¬(tipPair l = c ∧ tipPair r = c) := by
    rintro ⟨ha, hb⟩
    obtain ⟨a, hmem⟩ := Finset.card_pos.mp (by omega : 0 < c.card)
    exact Finset.disjoint_left.mp hr.2.2.1 (pair_subset _ (ha.symm ▸ hmem))
      (pair_subset _ (hb.symm ▸ hmem))
  unfold tipPair at hd ⊢
  split_ifs <;> first | tauto | simp only [add_zero, zero_add]

theorem cherry_count (hr : Represents x h l r) (hn : 3 ≤ x.card) :
    (∑ c ∈ x.powersetCard 2, if c ∈ h then (1 : ℝ) else 0) = 1 + branchValue x h := by
  rw [hr.sum_cherries hn (fun _ => 1), branchValue, branching_iff hr]
  have sz := hr.size
  split_ifs <;> first | omega | norm_num

/-- Deleting a cherry retains a branching root precisely when the opposite
arm has at least two leaves and the chosen arm has at least four. -/
theorem surviving_count (hr : Represents x h l r) (hn : 3 ≤ x.card) :
    (∑ c ∈ x.powersetCard 2,
      if c ∈ h then branchValue (x \ c) (restrictTree h (x \ c)) else 0) =
      2 * branchValue x h - sides 2 x h - sides 3 x h := by
  let f := fun c => branchValue (x \ c) (restrictTree h (x \ c))
  have arm {l r : List ℕ} (hr : Represents x h l r) :
      (if 2 ≤ l.length then f (tipPair l) else 0) =
        if 4 ≤ l.length ∧ 2 ≤ r.length then (1 : ℝ) else 0 := by
    by_cases hl : 2 ≤ l.length
    · obtain ⟨t, ht, he⟩ := hr.remove_left (pair_subset l) (by rw [pair_card hr.1 hl]; omega)
      rw [pair_card hr.1 hl] at he
      simp only [hl, ↓reduceIte, f, branchValue, branching_iff ht]
      split_ifs <;> first | omega | rfl
    · simp [hl, show ¬4 ≤ l.length by omega]
  rw [hr.sum_cherries hn f, arm hr, arm hr.swap, branchValue, branching_iff hr,
    sides_eq hr, sides_eq hr]
  split_ifs <;> first | omega | norm_num

end Represents

end Bicomb
