module

public import CoupledQuartets.Allocation
import Mathlib.Data.Finset.Powerset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Ring

@[expose] public section

noncomputable section

namespace CoupledQuartets


variable {v : ℕ} {N : Network v}

def leaves (p : Pair) : Finset Label := {p.val.1,p.val.2}

lemma leaves_card (p : Pair) : (leaves p).card = 2 :=
  Finset.card_pair p.property.ne

lemma leaves_subset (p : Pair) (A : Finset Label) :
    leaves p ⊆ A ↔ p.val.1 ∈ A ∧ p.val.2 ∈ A := by
  simp only [leaves,Finset.insert_subset_iff,Finset.singleton_subset_iff]

lemma leaves_injective : Function.Injective leaves := by
  intro p q eq
  have e : p.val.1 = q.val.1 ∨ p.val.1 = q.val.2 := by
    simpa [leaves] using (show p.val.1 ∈ leaves q by rw [← eq];simp [leaves])
  have f : q.val.1 = p.val.1 ∨ q.val.1 = p.val.2 := by
    simpa [leaves] using (show q.val.1 ∈ leaves p by rw [eq];simp [leaves])
  have g : p.val.2 = q.val.1 ∨ p.val.2 = q.val.2 := by
    simpa [leaves] using (show p.val.2 ∈ leaves q by rw [← eq];simp [leaves])
  have hp := p.property
  have hq := q.property
  have eq1 := le_antisymm (show p.val.1 ≤ q.val.1 from
      f.elim (fun c => c.ge) (fun c => hp.le.trans_eq c.symm))
    (e.elim (fun c => c.ge) (fun c => hq.le.trans_eq c.symm))
  exact Subtype.ext (Prod.ext eq1
    (g.resolve_left fun c => hp.ne (eq1.trans c.symm)))

lemma card_pairs (A : Finset Label) :
    (Finset.univ.filter (fun p : Pair => p.val.1 ∈ A ∧ p.val.2 ∈ A)).card =
    A.card.choose 2 := by
  rw [← Finset.card_powersetCard]
  apply Finset.card_nbij leaves
  · intro p hp
    exact Finset.mem_powersetCard.mpr
      ⟨(leaves_subset _ _).mpr (Finset.mem_filter.mp hp).2,leaves_card p⟩
  · exact leaves_injective.injOn
  · intro B hB
    obtain ⟨h,hc⟩ := Finset.mem_powersetCard.mp hB
    obtain ⟨i,j,hij,rfl⟩ := Finset.card_eq_two.mp hc
    rcases lt_or_gt_of_ne hij with lt|gt
    · exact ⟨⟨(i,j),lt⟩,Finset.mem_filter.mpr
        ⟨Finset.mem_univ _,(leaves_subset _ _).mp h⟩,rfl⟩
    · rw [Finset.pair_comm] at h ⊢
      exact ⟨⟨(j,i),gt⟩,Finset.mem_filter.mpr
        ⟨Finset.mem_univ _,(leaves_subset _ _).mp h⟩,rfl⟩

def matching (A : Finset Label) (i : Resolution) : Finset Pair :=
  Finset.univ.filter fun p : Pair => p.val.1 ∈ A ∧ p.val.2 ∈ A ∧ resolution p = i

lemma total_matching (A : Finset Label) :
    ∑ i, (matching A i).card = A.card.choose 2 := by
  let B := Finset.univ.filter (fun p : Pair => p.val.1 ∈ A ∧ p.val.2 ∈ A)
  have me (i : Resolution) : matching A i = B.filter (fun p => resolution p = i) := by
    ext p
    simp [matching,B,and_assoc]
  simp_rw [me]
  rw [Finset.sum_card_fiberwise_eq_card_filter]
  simpa [B] using card_pairs A

lemma keep_nonneg (h : valid N) (s : QuartetState v) (a : Label → Slot) (j : Slot) :
    0 ≤ keep N s a j := pow_nonneg (h.1 _ _).1 _

lemma keep_le (h : valid N) (s : QuartetState v) (a : Label → Slot) (j : Slot) :
    keep N s a j ≤ 1 := pow_le_one₀ (h.1 _ _).1 (h.1 _ _).2

lemma hit_nonneg (h : valid N) (s : QuartetState v) (a : Label → Slot) (j : Slot)
    (i : Resolution) : 0 ≤ hit N s a j i := by
  unfold hit
  split
  · exact le_rfl
  · exact mul_nonneg (div_nonneg (sub_nonneg.mpr (keep_le h s a j)) (Nat.cast_nonneg _))
      (Nat.cast_nonneg _)

lemma total_hit (N : Network v) (s : QuartetState v) (a : Label → Slot) (j : Slot) :
    ∑ i, hit N s a j i = 1 - keep N s a j := by
  by_cases e : pairCount s a j = 0
  · simp [hit,keep,e]
  simp only [hit,ite_eq_right e]
  rw [← Finset.mul_sum,← Nat.cast_sum]
  change _ / _ * ((∑ i, (matching (active s a j) i).card : ℕ) : ℝ) = _
  rw [total_matching]
  exact div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr e)

lemma value_distribution (h : valid N) (b : Bool) (k : ℕ) (s : QuartetState v) :
    (∀ i, 0 ≤ value N b k s i) ∧ (∑ i, value N b k s i) = 1 := by
  have uniform : (0:ℝ) ≤ 1/3 ∧ (∑ _ : Resolution, (1:ℝ)/3) = 1 := by
    constructor
    · exact div_nonneg zero_le_one (by norm_num)
    · norm_num [Resolution]
  induction k generalizing s with
  | zero => exact ⟨fun _ => uniform.1,uniform.2⟩
  | succ k ih =>
    by_cases hz : (latest s).val = 0
    · simp only [value,ite_eq_left hz]
      exact ⟨fun _ => uniform.1,uniform.2⟩
    simp only [value,ite_eq_right hz]
    constructor
    · intro i
      refine Finset.sum_nonneg fun a _ => mul_nonneg (allocation_nonneg h b s a) ?_
      exact add_nonneg
        (add_nonneg (hit_nonneg h _ _ _ _)
          (mul_nonneg (keep_nonneg h _ _ _) (hit_nonneg h _ _ _ _)))
        (mul_nonneg (mul_nonneg (keep_nonneg h _ _ _) (keep_nonneg h _ _ _))
          ((ih _).1 i))
    · rw [Finset.sum_comm,← allocation_total h b s]
      apply Finset.sum_congr rfl
      intro a _
      rw [← Finset.mul_sum,Finset.sum_add_distrib,Finset.sum_add_distrib,
        ← Finset.mul_sum,← Finset.mul_sum,total_hit,total_hit,(ih _).2]
      ring

theorem cf_distribution {v : ℕ} (N : Network v) (h : valid N)
    (common : Bool) (s : QuartetState v) :
    (∀ i, 0 ≤ cf N common s i) ∧ (∑ i, cf N common s i) = 1 :=
  value_distribution h common _ s

end CoupledQuartets
