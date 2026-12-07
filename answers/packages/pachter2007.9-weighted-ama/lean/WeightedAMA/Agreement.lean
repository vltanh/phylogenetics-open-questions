import WeightedAMA.Metric

open Finset

namespace WeightedAMA

variable {n m : ℕ}

private theorem bit_and_self (p : Prop) : bit (p ∧ p) = bit p := by simp

private theorem bit_set_sum {ι : Type*} [Fintype ι] [DecidableEq ι]
    (u : Finset ι) (f : ι → ℝ) : ∑ i, f i * bit (i ∈ u) = ∑ i ∈ u, f i := by
  classical
  simp [bit, mul_ite, sum_ite_mem]

private theorem left_active (A : Matching n m) (i : Fin n) :
    ¬ leftGap A i ↔ i ∈ A.image Prod.fst := by
  classical
  simp only [leftGap, not_forall, not_not, mem_image]
  constructor
  · rintro ⟨j,h⟩; exact ⟨(i,j),h,rfl⟩
  · rintro ⟨⟨k,j⟩,h,rfl⟩; exact ⟨j,h⟩

private theorem right_active (A : Matching n m) (j : Fin m) :
    ¬ rightGap A j ↔ j ∈ A.image Prod.snd := by
  classical
  simp only [rightGap, not_forall, not_not, mem_image]
  constructor
  · rintro ⟨i,h⟩; exact ⟨(i,j),h,rfl⟩
  · rintro ⟨⟨i,k⟩,h,rfl⟩; exact ⟨i,h⟩

private theorem left_inj {A : Matching n m} (valid : Valid A) :
    ∀ e ∈ A, ∀ f ∈ A, e.1 = f.1 → e = f := by
  intro e he f hf eq
  by_contra diff
  rcases valid e he f hf diff with h | h <;> simp_all

private theorem right_inj {A : Matching n m} (valid : Valid A) :
    ∀ e ∈ A, ∀ f ∈ A, e.2 = f.2 → e = f := by
  intro e he f hf eq
  by_contra diff
  rcases valid e he f hf diff with h | h <;> simp_all

private theorem gap_complement {ι : Type*} [Fintype ι] [DecidableEq ι]
    (p : ι → Prop) (u : Finset ι) (f : ι → ℝ) (used : ∀ i, ¬ p i ↔ i ∈ u) :
    (∑ i, f i * bit (p i)) = (∑ i, f i) - ∑ i ∈ u, f i := by
  classical
  rw [← bit_set_sum u f, ← sum_sub_distrib]
  apply sum_congr rfl
  intro i _
  by_cases h : p i
  · simp [bit,h,← used]
  · simp [bit,h, (used i).mp h]

private theorem left_sum (A : Matching n m) (valid : Valid A) (f : Fin n → ℝ) :
    (∑ i, f i * bit (leftGap A i)) = (∑ i, f i) - ∑ e ∈ A, f e.1 := by
  rw [gap_complement (leftGap A) (A.image Prod.fst) f (left_active A), sum_image (left_inj valid)]

private theorem right_sum (A : Matching n m) (valid : Valid A) (f : Fin m → ℝ) :
    (∑ j, f j * bit (rightGap A j)) = (∑ j, f j) - ∑ e ∈ A, f e.2 := by
  rw [gap_complement (rightGap A) (A.image Prod.snd) f (right_active A), sum_image (right_inj valid)]

private theorem weight_mass (W : Weights n m) (A : Matching n m) (valid : Valid A) :
    mass W A = (∑ i, W.left i) + (∑ j, W.right j) +
      ∑ e ∈ A, (W.matchWeight e - W.left e.1 - W.right e.2) := by
  unfold mass agreement
  simp only [bit_and_self]
  rw [bit_set_sum, left_sum A valid, right_sum A valid]
  simp only [sum_sub_distrib]
  ring

private theorem bitDiff_decomp (a b : Prop) : bitDiff a b = bit a + bit b - 2 * bit (a ∧ b) := by
  classical
  by_cases ha : a <;> by_cases hb : b <;> norm_num [bitDiff,bit,ha,hb]

private theorem sum_feature_decomp {ι : Type*} [Fintype ι] (w : ι → ℝ) (a b : ι → Prop) :
    ∑ i, w i * bitDiff (a i) (b i) =
        (∑ i, w i * bit (a i)) + (∑ i, w i * bit (b i)) - 2 * ∑ i, w i * bit (a i ∧ b i) := by
  rw [mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
  exact sum_congr rfl (fun _ _ => by rw [bitDiff_decomp]; ring)

/-- The mismatch sum is half the total feature mass less the intersection. -/
theorem distance_agreement (W : Weights n m) (A B : Matching n m) :
    distance W A B = (mass W A + mass W B) / 2 - agreement W A B := by
  unfold distance mass agreement
  rw [sum_feature_decomp,sum_feature_decomp,sum_feature_decomp]
  simp only [bit_and_self]
  ring

/-- A constant-minus-distance agreement requires match weights to be sums of endpoint weights. -/
theorem agreement_constant_iff (W : Weights n m) :
    (∃ C : ℝ, ∀ A B, Valid A → Valid B → agreement W A B = C - distance W A B) ↔
      EndpointAdditive W := by
  constructor
  · rintro ⟨c,h⟩ e
    have emptyValid : Valid (∅ : Matching n m) := by simp [Valid]
    have oneValid : Valid ({e} : Matching n m) := by simp [Valid]
    have z := h ∅ ∅ emptyValid emptyValid
    have s := h {e} {e} oneValid oneValid
    have dz : distance W ∅ ∅ = 0 := by simp [distance,bitDiff]
    have ds : distance W {e} {e} = 0 := by simp [distance,bitDiff]
    rw [dz, ← mass, weight_mass W ∅ emptyValid] at z
    rw [ds, ← mass, weight_mass W {e} oneValid] at s
    simp only [sum_empty, add_zero, sub_zero, sum_singleton] at z s
    linarith
  · intro additive
    unfold EndpointAdditive at additive
    refine ⟨(∑ i, W.left i) + ∑ j, W.right j, ?_⟩
    intro A B av bv
    have m (X : Matching n m) (valid : Valid X) : mass W X = (∑ i, W.left i) + ∑ j, W.right j := by
      rw [weight_mass W X valid]
      simp only [additive, add_sub_cancel_left, sub_self, sum_const_zero, add_zero]
    rw [distance_agreement, m A av, m B bv]
    ring

private theorem risk_feature {ι τ : Type*} [Fintype ι] (states : Finset τ) (p : τ → ℝ)
    (normalized : ∑ B ∈ states, p B = 1) (w : ι → ℝ) (a : ι → Prop) (b : τ → ι → Prop) :
    (∑ B ∈ states, p B * ∑ i, w i * bitDiff (a i) (b B i)) =
      ∑ i, w i * ((∑ B ∈ states, p B * bit (b B i)) -
        bit (a i) * (2 * (∑ B ∈ states, p B * bit (b B i)) - 1)) := by
  classical
  simp_rw [mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  simp only [← mul_left_comm (w i), ← mul_sum]
  congr 1
  by_cases ha : a i
  · have eq (B : τ) : bitDiff (a i) (b B i) = 1 - bit (b B i) := by
      by_cases hb : b B i <;> simp [bitDiff,bit,ha,hb]
    simp_rw [eq, mul_sub, mul_one, sum_sub_distrib, normalized, bit, if_pos ha, one_mul]
    ring
  · have eq (B : τ) : bitDiff (a i) (b B i) = bit (b B i) := by
      by_cases hb : b B i <;> simp [bitDiff,bit,ha,hb]
    simp_rw [eq]
    simp [bit,ha]

private theorem risk_score (W : Weights n m) (states : Finset (Matching n m))
    (p : Matching n m → ℝ) (normalized : (∑ B ∈ states, p B) = 1) (A : Matching n m) (av : Valid A) :
    let marginal := rowMarginals states p
    let base := (∑ e, W.matchWeight e * marginal.1 e) +
      (∑ i, W.left i * (1 - marginal.2.1 i)) + (∑ j, W.right j * (1 - marginal.2.2 j))
    risk W states p A = (base - gains W marginal A) / 2 := by
  classical
  let marginal := rowMarginals states p
  unfold risk distance
  dsimp only
  simp_rw [← mul_div_assoc, ← sum_div]
  congr 1
  simp_rw [mul_add, sum_add_distrib]
  rw [risk_feature states p normalized W.matchWeight (· ∈ A) (fun B e => e ∈ B)]
  rw [risk_feature states p normalized W.left (leftGap A) leftGap]
  rw [risk_feature states p normalized W.right (rightGap A) rightGap]
  change (∑ e, W.matchWeight e * (marginal.1 e - bit (e ∈ A) * (2 * marginal.1 e - 1))) +
    (∑ i, W.left i * (marginal.2.1 i - bit (leftGap A i) * (2 * marginal.2.1 i - 1))) +
    (∑ j, W.right j * (marginal.2.2 j - bit (rightGap A j) * (2 * marginal.2.2 j - 1))) = _
  simp only [mul_sub, sum_sub_distrib, gains]
  simp_rw [mul_left_comm _ (bit _), mul_comm (bit _) (_ * _)]
  rw [bit_set_sum, left_sum A av, right_sum A av]
  simp only [mul_one]
  rw [bit_set_sum A W.matchWeight, left_sum A av W.left, right_sum A av W.right]
  dsimp only [marginal]
  have twice {ι : Type} [Fintype ι] (w v : ι → ℝ) :
      (∑ i, w i * (2 * v i)) = 2 * ∑ i, w i * v i := by
    rw [mul_sum]
    exact sum_congr rfl (fun _ _ => by ring)
  rw [twice W.left (rowMarginals states p).2.1, twice W.right (rowMarginals states p).2.2]
  ring

/-- Comparing posterior risks is equivalent to the opposite ordering of total match gains. -/
theorem posterior_risk_order (W : Weights n m) (states : Finset (Matching n m))
    (p : Matching n m → ℝ) (normalized : (∑ B ∈ states, p B) = 1)
    (A B : Matching n m) (aValid : Valid A) (bValid : Valid B) :
    risk W states p A ≤ risk W states p B ↔
      gains W (rowMarginals states p) B ≤ gains W (rowMarginals states p) A := by
  rw [risk_score W states p normalized A aValid, risk_score W states p normalized B bValid]
  constructor <;> intro h <;> linarith

end WeightedAMA
