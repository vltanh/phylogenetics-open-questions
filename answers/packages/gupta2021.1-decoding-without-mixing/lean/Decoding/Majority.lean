module
public import Decoding.Histories

@[expose] public noncomputable section
namespace Decoding
open Modes

private lemma block_order {b : ℕ} {z : Bool} {f g : (Fin b → Bool) → ℝ}
    (le : ∀ x, f x ≤ g x) : mean (blockLaw b z) f ≤ mean (blockLaw b z) g := by
  rw [mean_block, mean_block]
  apply Finset.sum_le_sum
  intro x _
  refine mul_le_mul_of_nonneg_left (le x) (Finset.prod_nonneg ?_)
  intro i _
  cases z <;> cases h : x i <;> norm_num [matchProb]

private lemma trace_integral (b m : ℕ) (δ : ℝ) (start : Bool) (f : List (Fin b → Bool) → ℝ) :
    mean (traceLaw b δ (m + 1) start) f =
      mean (step δ start) fun z => mean (blockLaw b z) fun x =>
        mean (traceLaw b δ m z) fun xs => f (x :: xs) := by
  simp only [traceLaw, mean_bind, mean_atom]

private lemma trace_order (b m : ℕ) (δ : ℝ) (start : Bool)
    (positive : 0 < δ) (small : δ < 1/2)
    (f g : List (Fin b → Bool) → ℝ) (le : ∀ x, f x ≤ g x) :
    mean (traceLaw b δ m start) f ≤ mean (traceLaw b δ m start) g := by
  induction m generalizing start f g with
  | zero => rw [traceLaw, mean_atom, mean_atom]; exact le []
  | succ m ih =>
    rw [trace_integral, trace_integral, mean_step, mean_step]
    refine add_le_add (mul_le_mul_of_nonneg_left ?_ (by linarith : 0 ≤ 1 - δ))
      (mul_le_mul_of_nonneg_left ?_ positive.le)
    all_goals
      apply block_order
      intro x
      exact ih _ (fun xs => f (x :: xs)) (fun xs => g (x :: xs)) fun xs => le _

theorem majorityMass (b m : ℕ) (δ : ℝ) (start : Bool) (blocks : 1 ≤ b) (sites : 1 ≤ m)
    (positive : 0 < δ) (small : δ < 1/2) (P : List (Fin b → Bool) → Prop)
    (h : ∀ bits, (∀ i : Fin b, bits.length < 2 * (bits.filter (fun z => z i)).length) → P bits) :
    1 - (b : ℝ) * (49/50 : ℝ)^m ≤ mass (traceLaw b δ m start) P := by
  have decay : (4801/4900 : ℝ)^m < (49/50 : ℝ)^m :=
    pow_lt_pow_left₀ (by norm_num) (by norm_num) (Nat.ne_of_gt sites)
  apply le_trans (sub_le_sub_left (mul_le_mul_of_nonneg_left decay.le (Nat.cast_nonneg b)) 1)
  apply le_trans (markovUniform b m δ start blocks positive.le (by linarith))
  unfold mass
  apply trace_order _ _ _ _ positive small
  intro xs
  simp only [exactDecoderIff blocks]
  split
  · rename_i hx
    rw [ite_eq_left (h xs hx)]
  · split <;> norm_num

theorem majorityExp (b m : ℕ) (δ : ℝ) (start : Bool) (blocks : 1 ≤ b) (sites : 1 ≤ m)
    (positive : 0 < δ) (small : δ < 1/2) (P : List (Fin b → Bool) → Prop)
    (h : ∀ bits, (∀ i : Fin b, bits.length < 2 * (bits.filter (fun z => z i)).length) → P bits) :
    1 - (b : ℝ) * Real.exp (-(m : ℝ)/50) ≤ mass (traceLaw b δ m start) P := by
  apply le_trans _ (majorityMass b m δ start blocks sites positive small P h)
  apply sub_le_sub_left
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [show -(m : ℝ) / 50 = (m : ℝ) * (-1/50) by ring, Real.exp_natCast_mul]
  exact pow_le_pow_left₀ (by norm_num) (by linarith [Real.add_one_le_exp (-1/50)]) m

end Decoding
