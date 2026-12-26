module

public import GuideDuration.Defs

@[expose] public section

namespace GuideDuration

open scoped BigOperators

theorem benchmark_boundary (a b c : ℚ) (weights : a + b + c = 1) :
    benchmarkDifference a b c < 0 ↔ 463 * a + 111 * b < 33 := by
  unfold benchmarkDifference
  constructor <;> intro h <;> linarith

theorem benchmark_rounding_certificates (a b c observed : ℚ) (weights : a + b + c = 1)
    (rounding : |observed - benchmarkDifference a b c| ≤ 1 / 1000) :
    (463 * a + 111 * b < 32 → observed < 0) ∧
    (34 < 463 * a + 111 * b → 0 < observed) := by
  unfold benchmarkDifference at rounding
  obtain ⟨lo, hi⟩ := abs_le.mp rounding
  constructor <;> intro h <;> linarith

theorem weighted_decoder_block_score (f : Law) (normalized : IsLaw f) (i : Choice) :
    scoreBlock f i = 1 + 3 * f i := by
  have card : Fintype.card Choice = 3 := by decide
  unfold scoreBlock
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i),
    Finset.card_univ, card]
  norm_num [normalized.2]
  ring

private lemma local_inj {blocks : ℕ} (a : Alignment blocks) :
    Function.Injective (fun j : Fin blocks => Pair.localPair j.val (a j)) := by
  intro j k h
  exact Fin.ext (Pair.localPair.inj h).1

private lemma local_mem (common : ℕ) {blocks : ℕ} (a : Alignment blocks)
    (j : Fin blocks) (i : Choice) :
    Pair.localPair j.val i ∈ pairs common a ↔ a j = i := by
  simp only [pairs, Finset.mem_union, Finset.mem_image, Finset.mem_univ,
    Pair.localPair.injEq, reduceCtorEq, and_false, exists_false, false_or, true_and]
  constructor
  · rintro ⟨k, h, e⟩
    exact Fin.ext h ▸ e
  · intro h
    exact ⟨j, rfl, h⟩

private lemma pairs_card (common : ℕ) {blocks : ℕ} (a : Alignment blocks) :
    (pairs common a).card = common + blocks := by
  have inj : Function.Injective Pair.common := fun _ _ h => Pair.common.inj h
  unfold pairs
  rw [Finset.card_union_of_disjoint, Finset.card_image_of_injective _ inj,
    Finset.card_image_of_injective _ (local_inj a), Finset.card_range, Finset.card_univ,
    Fintype.card_fin]
  rw [Finset.disjoint_left]
  intro x hx hy
  obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hx
  obtain ⟨j, _, eq⟩ := Finset.mem_image.mp hy
  cases eq

private lemma pairs_diff (common : ℕ) {blocks : ℕ} (a b : Alignment blocks) :
    (pairs common a \ pairs common b).card =
      (Finset.univ.filter fun j => a j ≠ b j).card := by
  have h : pairs common a \ pairs common b =
      (Finset.univ.filter fun j => a j ≠ b j).image
        (fun j => Pair.localPair j.val (a j)) := by
    ext x
    constructor
    · intro hx
      obtain ⟨ha,hb⟩ := Finset.mem_sdiff.mp hx
      rcases Finset.mem_union.mp ha with m | m
      · exact (hb (Finset.mem_union_left _ m)).elim
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp m
      have ne : a j ≠ b j := fun eq => hb ((local_mem common b j _).mpr eq.symm)
      exact Finset.mem_image.mpr ⟨j, Finset.mem_filter.mpr ⟨hj,ne⟩, rfl⟩
    · intro hx
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hx
      have ne := (Finset.mem_filter.mp hj).2
      exact Finset.mem_sdiff.mpr ⟨(local_mem common a j _).mpr rfl,
        fun h => ne ((local_mem common b j _).mp h).symm⟩
  rw [h, Finset.card_image_of_injective _ (local_inj a)]

private lemma loss_terms (common blocks : ℕ) (prediction : Alignment blocks) (truth : Choice) :
    loss (pairs common prediction) (pairs common (uniformAlignment blocks truth)) =
      let d := ((Finset.univ.filter fun j => prediction j ≠ truth).card : ℚ) /
        ((common + blocks : ℕ) : ℚ)
      (d + d) / 2 := by
  have eq := (pairs_card common (uniformAlignment blocks truth)).trans
    (pairs_card common prediction).symm
  unfold loss
  rw [Finset.card_sdiff_comm eq, pairs_diff, pairs_card, pairs_card]
  rfl

theorem sp_loss_eq_block_disagreements (common blocks : ℕ) (nonempty : 0 < common)
    (prediction : Alignment blocks) (truth : Choice) :
    loss (pairs common prediction) (pairs common (uniformAlignment blocks truth)) =
      ((Finset.univ.filter fun j => prediction j ≠ truth).card : ℚ) /
        ((common + blocks : ℕ) : ℚ) := by
  rw [loss_terms]
  have pos : 0 < ((common + blocks : ℕ) : ℚ) := by positivity
  dsimp
  field_simp
  ring

private lemma block_sum (common blocks : ℕ) (p : Law) (prediction : Alignment blocks)
    (h : ∀ i, loss (pairs common prediction) (pairs common (uniformAlignment blocks i)) =
      ((Finset.univ.filter fun j => prediction j ≠ i).card : ℚ) /
        ((common + blocks : ℕ) : ℚ)) :
    (∑ i, p i * loss (pairs common prediction) (pairs common (uniformAlignment blocks i))) =
      (∑ j : Fin blocks, ((∑ i, p i) - p (prediction j))) / ((common + blocks : ℕ) : ℚ) := by
  simp only [h, ← mul_div_assoc, ← Finset.sum_div]
  congr 1
  simp only [Finset.card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one,
    Nat.cast_zero, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  calc
    _ = ∑ i, (p i - if prediction j = i then p i else 0) := by
      apply Finset.sum_congr rfl
      intro i _
      by_cases e : prediction j = i <;> simp [e]
    _ = _ := by rw [Finset.sum_sub_distrib]; simp

lemma risk_block_sum (common blocks : ℕ) (positive : 0 < common) (p : Law) (hp : IsLaw p)
    (prediction : Alignment blocks) :
    (∑ i, p i * loss (pairs common prediction) (pairs common (uniformAlignment blocks i))) =
      (∑ j : Fin blocks, (1 - p (prediction j))) / ((common + blocks : ℕ) : ℚ) := by
  rw [block_sum common blocks p prediction
    (sp_loss_eq_block_disagreements common blocks positive prediction), hp.2]

private lemma choice_sum (f : Law) :
    ∑ i, f i = f .worst + f .guide + f .best := by
  have all : (Finset.univ : Finset Choice) = {.worst, .guide, .best} := by decide
  simp [all, add_assoc]

theorem comparison_formula (common blocks : ℕ) (p d : Law) (normalized : IsLaw d) :
    riskDifference common blocks p d =
      (blocks : ℚ) / ((common + blocks : ℕ) : ℚ) *
        ((p .guide - p .worst) * d .worst - (p .best - p .guide) * d .best) := by
  have uniform (i : Choice) :
      (∑ k, p k * loss (pairs common (uniformAlignment blocks i))
        (pairs common (uniformAlignment blocks k))) =
        (blocks : ℚ) * ((∑ k, p k) - p i) / ((common + blocks : ℕ) : ℚ) := by
    rw [block_sum common blocks p (uniformAlignment blocks i)]
    · simp [uniformAlignment, mul_sub]
    intro k
    rw [loss_terms]
    dsimp
    ring
  have hd := normalized.2
  rw [choice_sum] at hd
  have guide : d .guide = 1 - d .worst - d .best := by linarith
  unfold riskDifference
  simp only [uniform]
  rw [choice_sum (fun i => d i * _), guide]
  ring

theorem refresh_reversible (p : Law) (normalized : IsLaw p) (r : ℚ) (i j : Choice) :
    p i * kernel p r i j = p j * kernel p r j i ∧
      (∑ k, p k * kernel p r k j) = p j := by
  constructor
  · by_cases eq : i = j
    · rw [eq]
    · simp [kernel, eq, Ne.symm eq]
      ring
  · simp only [kernel, mul_add, Finset.sum_add_distrib, mul_ite, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true, ← Finset.sum_mul, normalized.2]
    ring

end GuideDuration
