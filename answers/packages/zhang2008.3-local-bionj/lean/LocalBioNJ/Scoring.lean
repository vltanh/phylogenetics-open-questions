import LocalBioNJ.Main

set_option autoImplicit false

open scoped BigOperators

namespace LocalBioNJ

private theorem cut_self {n : ℕ} (S : Finset (Fin n)) (w : ℝ) (a : Fin n) :
    cutDistance S w a a = 0 := by simp [cutDistance]

private theorem pendant_as_cuts {n : ℕ} (p : Fin n → ℝ) (a b : Fin n) :
    (if a = b then 0 else p a + p b) = ∑ i : Fin n, cutDistance {i} (p i) a b := by
  by_cases ab : a = b
  · subst b
    simp [cut_self]
  · rw [ite_eq_right ab]
    symm
    calc
      _ = ∑ i : Fin n, ((if i = a then p i else 0) + (if i = b then p i else 0)) := by
        apply Finset.sum_congr rfl
        intro i _
        by_cases ia : i = a <;> by_cases ib : i = b <;>
          simp_all [cutDistance, Finset.mem_singleton, eq_comm]
      _ = _ := by simp [Finset.sum_add_distrib]

private theorem score_similarity {n : ℕ} (T : WeightedSplits n) (a b : Fin n) (ab : a ≠ b) :
    -(q T.distance Finset.univ a b) / 2 =
      (∑ i : Fin n, T.pendant i) + ∑ S ∈ T.splits, T.length S * oppositeReward S a b := by
  have decompose (x y : Fin n) : T.distance x y =
      (∑ i : Fin n, cutDistance {i} (T.pendant i) x y) +
        ∑ S ∈ T.splits, cutDistance S (T.length S) x y := by
    by_cases isEq : x = y
    · subst y; simp [WeightedSplits.distance, cut_self]
    · rw [WeightedSplits.distance, ite_eq_right isEq, ← pendant_as_cuts, ite_eq_right isEq]
  have linear {α : Type} (f : Finset α) (M : α → Matrix n) :
      q (fun x y => ∑ v ∈ f, M v x y) Finset.univ a b =
        ∑ v ∈ f, q (M v) Finset.univ a b := by
    unfold q
    simp only [Finset.mul_sum, Finset.sum_sub_distrib]
    congr 1
    · congr 1; exact Finset.sum_comm
    · exact Finset.sum_comm
  have linearAdd (D E : Matrix n) :
      q (fun x y => D x y + E x y) Finset.univ a b =
        q D Finset.univ a b + q E Finset.univ a b := by
    simp only [q, Finset.sum_add_distrib]
    ring
  have negative {α : Type} (f : Finset α) (F : α → ℝ) :
      -(∑ v ∈ f, F v) / 2 = ∑ v ∈ f, -F v / 2 := by
    rw [← Finset.sum_neg_distrib, Finset.sum_div]
  rw [show T.distance = fun x y => (∑ i : Fin n, cutDistance {i} (T.pendant i) x y) +
    ∑ S ∈ T.splits, cutDistance S (T.length S) x y from funext fun x => funext (decompose x)]
  rw [linearAdd, linear, linear, neg_add, add_div, negative, negative]
  simp_rw [split_score _ _ _ _ ab]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  by_cases ai : a = i
  · have bi : b ≠ i := fun h => ab (ai.trans h.symm)
    simp [oppositeReward, ai, bi]
  · simp [oppositeReward, ai]

private theorem reward_preference {n : ℕ} (S : Finset (Fin n)) (a b c : Fin n)
    (same : a ∈ S ↔ b ∈ S) (left : 2 ≤ S.card) (right : 2 ≤ (Finset.univ \ S).card) :
    oppositeReward S a c ≤ oppositeReward S a b ∧
      ((¬ (b ∈ S ↔ c ∈ S)) → oppositeReward S a c < oppositeReward S a b) := by
  have l : (2 : ℝ) ≤ S.card := by exact_mod_cast left
  have r : (2 : ℝ) ≤ (Finset.univ \ S).card := by exact_mod_cast right
  by_cases ha : a ∈ S <;> by_cases hb : b ∈ S <;> by_cases hc : c ∈ S <;>
    simp [oppositeReward, ha, hb, hc] at same ⊢ <;> constructor <;> first | omega | (apply Finset.card_pos.mp; omega)

/-- A cherry strictly wins its row against any leaf separated from it by a cut. -/
theorem true_cherry_row_of_cut {n : ℕ} (T : WeightedSplits n)
    (tree : PositiveBinary T) (a b c : Fin n) (ab : a ≠ b) (ac : a ≠ c)
    (cherry : CherryIn T Finset.univ a b)
    (witness : ∃ S ∈ T.splits, ¬ (b ∈ S ↔ c ∈ S)) :
    q T.distance Finset.univ a b < q T.distance Finset.univ a c := by
  have preference (U : Finset (Fin n)) (hU : U ∈ T.splits) := by
    have ⟨left, right, positive⟩ := tree.2.2.1 U hU
    have same := cherry U hU (by simpa using left) right
    exact reward_preference U a b c same left right
  obtain ⟨S, hS, distinct⟩ := witness
  have score := Finset.sum_lt_sum
    (fun U hU => mul_le_mul_of_nonneg_left (preference U hU).1 (tree.2.2.1 U hU).2.2.le)
    ⟨S, hS, mul_lt_mul_of_pos_left ((preference S hS).2 distinct) (tree.2.2.1 S hS).2.2⟩
  linarith [score_similarity T a b ab, score_similarity T a c ac]


private theorem protected_not_bad {n : ℕ} (T : WeightedSplits n) (next : Fin n → Fin n)
    (a : Fin n) (reverses : next (next a) = a)
    (cherry : CherryIn T Finset.univ a (next a)) : a ∉ BadStarts T next := by
  classical
  intro hit
  obtain ⟨i, j, _, ⟨hi, hj, k, hit⟩, bad⟩ := (Finset.mem_filter.mp hit).2
  have every (m : ℕ) : (next^[m]) a = a ∨ (next^[m]) a = next a := by
    induction m with
    | zero => exact Or.inl rfl
    | succ m ih =>
      rw [Function.iterate_succ_apply']
      rcases ih with first | second
      · exact Or.inr (congrArg next first)
      · exact Or.inl ((congrArg next second).trans reverses)
  have reaches (u v : Fin n) (redirect : next u = v) (visit : (next^[k]) a = u) :
      CherryIn T Finset.univ u v := by
    rcases every k with first | second
    · have ua := visit.symm.trans first
      have va := redirect.symm.trans (congrArg next ua)
      simpa only [ua, va] using cherry
    · have ua := visit.symm.trans second
      have va := redirect.symm.trans ((congrArg next ua).trans reverses)
      have reversed : CherryIn T Finset.univ (next a) a := fun S hS hL hR => (cherry S hS hL hR).symm
      simpa only [ua, va] using reversed
  rcases hit with hit | hit
  · exact bad (reaches i j hi hit)
  · exact bad (fun S hS hL hR => (reaches j i hj hit S hS hL hR).symm)

/-- Starts in reciprocal true-cherry pairs are protected; any false pair contributes two starts. -/
theorem protected_starts_bound {n : ℕ} (T : WeightedSplits n) (next : Fin n → Fin n)
    (P : Finset (Fin n)) (knownPairs : ∀ a ∈ P,
      next (next a) = a ∧ CherryIn T Finset.univ a (next a)) :
    (BadStarts T next).card ≤ n - P.card ∧
      (n ≤ P.card + 1 → (BadStarts T next).card = 0) := by
  classical
  have excluded : BadStarts T next ⊆ Finset.univ \ P := by
    intro a ha
    refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, ?_⟩
    intro hP
    exact protected_not_bad T next a (knownPairs a hP).1 (knownPairs a hP).2 ha
  have hb := Finset.card_le_card excluded
  rw [Finset.card_sdiff_of_subset (Finset.subset_univ P), Finset.card_univ, Fintype.card_fin] at hb
  refine ⟨hb, ?_⟩
  intro close
  by_contra nonzero
  obtain ⟨a, ha⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero nonzero)
  obtain ⟨i, j, distinct, ⟨hi,hj,_⟩, bad⟩ := (Finset.mem_filter.mp ha).2
  have memI : i ∈ BadStarts T next := by
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, i,j,distinct,⟨hi,hj,0,Or.inl rfl⟩,bad⟩
  have memJ : j ∈ BadStarts T next := by
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, i,j,distinct,⟨hi,hj,0,Or.inr rfl⟩,bad⟩
  have two := Finset.one_lt_card.mpr ⟨i, memI, j, memJ, distinct⟩
  omega

end LocalBioNJ
