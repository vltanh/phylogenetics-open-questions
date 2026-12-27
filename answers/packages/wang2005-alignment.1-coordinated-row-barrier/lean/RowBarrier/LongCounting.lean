module

public import RowBarrier.LongDefs
public import RowBarrier.Attainment

@[expose] public section
namespace RowBarrier

variable {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]

lemma pair_equal_length (g d : ℚ) (S T : Finset ℕ) (L : ℕ)
    (hS : S.card = L) (hT : T.card = L) :
    crossPair g d S T = 2 * g * L - (2 * g - d) * ((S ∩ T).card : ℚ) := by
  have h1 := Finset.card_sdiff_add_card_inter S T
  have h2 := Finset.card_sdiff_add_card_inter T S
  rw [hS] at h1
  rw [hT, Finset.inter_comm T S] at h2
  have h1Q : ((S \ T).card : ℚ) + ((S ∩ T).card : ℚ) = L := by exact_mod_cast h1
  have h2Q : ((T \ S).card : ℚ) + ((S ∩ T).card : ℚ) = L := by exact_mod_cast h2
  have e1 : ((S \ T).card : ℚ) = L - ((S ∩ T).card : ℚ) := by linarith
  have e2 : ((T \ S).card : ℚ) = L - ((S ∩ T).card : ℚ) := by linarith
  simp only [crossPair, samePair, Nat.cast_add]
  rw [e1, e2]
  ring

lemma same_equal_length (g : ℚ) (S T : Finset ℕ) (hST : S.card = T.card) :
    samePair g S T = 2 * g * ((S \ T).card : ℚ) := by
  have h1 := Finset.card_sdiff_add_card_inter S T
  have h2 := Finset.card_sdiff_add_card_inter T S
  rw [Finset.inter_comm T S, ← hST] at h2
  have hc : (T \ S).card = (S \ T).card := by omega
  simp [samePair, hc]
  ring

lemma samePair_nonneg (g : ℚ) (hg : 0 ≤ g) (S T : Finset ℕ) :
    0 ≤ samePair g S T := by unfold samePair; positivity

lemma samePair_comm (g : ℚ) (S T : Finset ℕ) : samePair g S T = samePair g T S := by
  simp [samePair, add_comm]

lemma sum_first (f : α → ℚ) :
    (∑ z ∈ pairs α β, f z.1) = (Fintype.card β : ℚ) * ∑ i, f i := by
  simp only [pairs, Finset.sum_product]
  simp [Finset.mul_sum, Finset.sum_mul, mul_comm]

lemma sum_second (f : β → ℚ) :
    (∑ z ∈ pairs α β, f z.2) = (Fintype.card α : ℚ) * ∑ i, f i := by
  simp only [pairs, Finset.sum_product]
  simp [Finset.mul_sum, Finset.sum_mul, mul_comm]

lemma sum_fixed_right (a : α → Finset ℕ) (P : Finset ℕ) (f : α → ℚ) :
    (∑ z ∈ pairs α α, if a z.2 = P then f z.1 else 0) =
      ((frozenRows a P).card : ℚ) * ∑ i, f i := by
  simp only [pairs, Finset.sum_product]
  simp_rw [sum_ite_card]
  simp [frozenRows, Finset.mul_sum]

lemma sum_fixed_left (a : α → Finset ℕ) (P : Finset ℕ) (f : α → ℚ) :
    (∑ z ∈ pairs α α, if a z.1 = P then f z.2 else 0) =
      ((frozenRows a P).card : ℚ) * ∑ i, f i := by
  simp only [pairs, Finset.sum_product]
  rw [Finset.sum_comm]
  simp_rw [sum_ite_card]
  simp [frozenRows, Finset.mul_sum]

theorem within_displacement_lower (g : ℚ) (hg : 0 ≤ g) (L : ℕ)
    (a : α → Finset ℕ) (P : Finset ℕ) (ha : HasLength L a) (hP : P.card = L) :
    2 * g * ((frozenRows a P).card : ℚ) * displacement a P ≤ withinScore g a := by
  have hpoint (i j : α) :
      (if a j = P then 2 * g * ((a i \ P).card : ℚ) else 0) +
      (if a i = P then 2 * g * ((a j \ P).card : ℚ) else 0) ≤
      samePair g (a i) (a j) := by
    by_cases hi : a i = P <;> by_cases hj : a j = P
    · simp [hi, hj, samePair]
    · rw [samePair_comm, same_equal_length g (a j) (a i) (by rw [ha j, ha i])]
      simp [hi, hj]
    · rw [same_equal_length g (a i) (a j) (by rw [ha i, ha j])]
      simp [hi, hj]
    · simpa [hi, hj] using samePair_nonneg g hg (a i) (a j)
  have hsum := Finset.sum_le_sum (s := pairs α α) (fun z _ => hpoint z.1 z.2)
  rw [Finset.sum_add_distrib, sum_fixed_right a P (fun i => 2 * g * ((a i \ P).card : ℚ)),
    sum_fixed_left a P (fun i => 2 * g * ((a i \ P).card : ℚ))] at hsum
  have hs : (∑ i, 2 * g * ((a i \ P).card : ℚ)) = 2 * g * displacement a P := by
    simp [displacement, Finset.mul_sum]
  rw [hs] at hsum
  unfold withinScore
  linarith

theorem intersection_anchor_bound (S T P Q : Finset ℕ) (hPQ : Disjoint P Q) :
    (S ∩ T).card ≤ (S \ P).card + (T \ Q).card := by
  have hs : S ∩ T ⊆ (S \ P) ∪ (T \ Q) := by
    intro x hx
    obtain ⟨hS,hT⟩ := Finset.mem_inter.mp hx
    by_cases hP : x ∈ P
    · apply Finset.mem_union_right
      apply Finset.mem_sdiff.mpr
      refine ⟨hT, ?_⟩
      intro hQ
      exact Finset.disjoint_left.mp hPQ hP hQ
    · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hS,hP⟩)
  exact le_trans (Finset.card_le_card hs) (Finset.card_union_le _ _)

theorem matching_displacement_upper (a : α → Finset ℕ) (b : β → Finset ℕ)
    (P Q : Finset ℕ) (hPQ : Disjoint P Q) :
    homMatched a b ≤ (Fintype.card β : ℚ) * displacement a P +
      (Fintype.card α : ℚ) * displacement b Q := by
  have hp (z : α × β) : ((a z.1 ∩ b z.2).card : ℚ) ≤
      ((a z.1 \ P).card : ℚ) + ((b z.2 \ Q).card : ℚ) := by
    exact_mod_cast intersection_anchor_bound (a z.1) (b z.2) P Q hPQ
  have hs := Finset.sum_le_sum (s := pairs α β) (fun z _ => hp z)
  rw [Finset.sum_add_distrib, sum_first (fun i => ((a i \ P).card : ℚ)),
    sum_second (fun i => ((b i \ Q).card : ℚ))] at hs
  exact hs

theorem displacement_upper (L : ℕ) (a : α → Finset ℕ) (P : Finset ℕ)
    (ha : HasLength L a) :
    displacement a P ≤ (L : ℚ) * ((changedRows a P).card : ℚ) := by
  have hp (i : α) : ((a i \ P).card : ℚ) ≤ if a i = P then 0 else (L : ℚ) := by
    by_cases hi : a i = P
    · simp [hi]
    · have hc : (a i \ P).card ≤ L :=
        (Finset.card_le_card Finset.sdiff_subset).trans_eq (ha i)
      simp only [hi, ↓reduceIte]
      exact_mod_cast hc
  have hs := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hp i)
  rw [sum_ite_card] at hs
  simpa [displacement, changedRows, mul_comm] using hs

lemma displacement_nonneg (a : α → Finset ℕ) (P : Finset ℕ) : 0 ≤ displacement a P := by
  unfold displacement
  positivity

lemma row_partition (a : α → Finset ℕ) (P : Finset ℕ) :
    (frozenRows a P).card + (changedRows a P).card = Fintype.card α := by
  simpa [frozenRows, changedRows] using
    filter_card_partition (Finset.univ : Finset α) (fun i => a i = P)

theorem homScore_decomposition (g d : ℚ) (L : ℕ) (a : α → Finset ℕ)
    (b : β → Finset ℕ) (ha : HasLength L a) (hb : HasLength L b) :
    homScore g d a b = withinScore g a + withinScore g b +
      2 * g * L * (Fintype.card α : ℚ) * (Fintype.card β : ℚ) -
      (2 * g - d) * homMatched a b := by
  have hp (z : α × β) := pair_equal_length g d (a z.1) (b z.2) L (ha z.1) (hb z.2)
  unfold homScore homMatched
  simp_rw [hp]
  rw [Finset.sum_sub_distrib]
  simp only [Finset.sum_const, pairs_card, nsmul_eq_mul, Nat.cast_mul]
  rw [← Finset.mul_sum]
  ring

end RowBarrier
