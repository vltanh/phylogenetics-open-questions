import SequenceRebirth.BinomialDefs
import SequenceRebirth.Subsequence

/-! The full finite binomial thinning sum and its actual iid-word interpretation.
No equilibrium eigenlaw is supplied as a hypothesis. -/

namespace SequenceRebirth

open scoped BigOperators Classical

theorem thinning_shifted (L m : ℕ) (p q A D : ℝ) :
    (∑ k ∈ Finset.range (L - m + 1),
      (L.choose (m + k) : ℝ) * ((m + k).choose m : ℝ) *
        p ^ (m + k) * q ^ (L - (m + k)) * A ^ m * D ^ k) =
      (L.choose m : ℝ) * (p * A) ^ m * (q + p * D) ^ (L - m) := by
  calc
    _ = ∑ k ∈ Finset.range (L - m + 1),
        ((L.choose m : ℝ) * (p * A) ^ m) *
          ((p * D) ^ k * q ^ ((L - m) - k) * ((L - m).choose k : ℝ)) := by
      apply Finset.sum_congr rfl
      intro k hk
      have hc : (L.choose (m + k) : ℝ) * ((m + k).choose m : ℝ) =
          (L.choose m : ℝ) * ((L - m).choose k : ℝ) := by
        have hcN := Nat.choose_mul (n := L) (k := m + k) (s := m) (by omega)
        have hcN' : L.choose (m + k) * (m + k).choose m =
            L.choose m * (L - m).choose k := by simpa using hcN
        exact_mod_cast hcN'
      have he : L - (m + k) = (L - m) - k := by omega
      rw [hc, he]
      simp only [pow_add, mul_pow]
      ring
    _ = ((L.choose m : ℝ) * (p * A) ^ m) * (p * D + q) ^ (L - m) := by
      rw [← Finset.mul_sum, ← add_pow]
    _ = _ := by rw [add_comm (p * D) q]

/-- Every term with fewer than m initial sites vanishes; all other terms are
summed, including both end points. -/
theorem binomial_thinning (L m : ℕ) (hm : m ≤ L) (p A D : ℝ) :
    (∑ n ∈ Finset.range (L + 1),
      binomialLength L p n * (n.choose m : ℝ) * A ^ m * D ^ (n - m)) =
      (L.choose m : ℝ) * (p * A) ^ m * (1 - p + p * D) ^ (L - m) := by
  let f : ℕ → ℝ := fun n =>
    binomialLength L p n * (n.choose m : ℝ) * A ^ m * D ^ (n - m)
  have hsplit : (∑ n ∈ Finset.range (L + 1), f n) =
      (∑ n ∈ Finset.range m, f n) +
        ∑ k ∈ Finset.range (L - m + 1), f (m + k) := by
    have hlen : m + (L - m + 1) = L + 1 := by omega
    simpa only [hlen] using Finset.sum_range_add f m (L - m + 1)
  have hz : (∑ n ∈ Finset.range m, f n) = 0 := by
    apply Finset.sum_eq_zero
    intro n hn
    simp only [f, Nat.choose_eq_zero_of_lt (Finset.mem_range.mp hn),
      Nat.cast_zero, mul_zero, zero_mul]
  change (∑ n ∈ Finset.range (L + 1), f n) = _
  rw [hsplit, hz, zero_add]
  calc
    _ = ∑ k ∈ Finset.range (L - m + 1),
        (L.choose (m + k) : ℝ) * ((m + k).choose m : ℝ) *
          p ^ (m + k) * (1 - p) ^ (L - (m + k)) * A ^ m * D ^ k := by
      apply Finset.sum_congr rfl
      intro k hk
      dsimp only [f, binomialLength]
      simp only [Nat.add_sub_cancel_left]
      ring
    _ = _ := thinning_shifted L m p (1 - p) A D

/-- The special affine thinning relation is verified separately from the word
experiment. This theorem derives its full length eigenlaw without an assumed sum. -/
theorem binomial_thinning_eigen (L m : ℕ) (hm : m ≤ L) (p C A D : ℝ)
    (hAD : 1 - p + p * D = A * (1 - p)) :
    (∑ n ∈ Finset.range (L + 1),
      binomialLength L p n * (n.choose m : ℝ) * (C * A ^ m * D ^ (n - m))) =
      (C * A ^ L) * binomialLength L p m := by
  calc
    _ = C * ∑ n ∈ Finset.range (L + 1),
        binomialLength L p n * (n.choose m : ℝ) * A ^ m * D ^ (n - m) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro n hn
      ring
    _ = C * ((L.choose m : ℝ) * (p * A) ^ m *
        (1 - p + p * D) ^ (L - m)) := by rw [binomial_thinning L m hm]
    _ = (C * A ^ L) * binomialLength L p m := by
      rw [hAD]
      simp only [binomialLength, mul_pow]
      have hpowers : A ^ m * A ^ (L - m) = A ^ L := by
        rw [← pow_add, Nat.add_sub_of_le hm]
      calc
        _ = (C * (L.choose m : ℝ) * p ^ m * (1 - p) ^ (L - m)) *
            (A ^ m * A ^ (L - m)) := by ring
        _ = _ := by rw [hpowers]; ring

theorem iid_input_noRebirth_length {α β : Type*} [Fintype α]
    (π : α → ℝ) (ν : β → ℝ) (P : α → β → ℝ)
    (hπ : ∑ a : α, π a = 1) (hmap : ∀ b, ∑ a : α, π a * P a b = ν b)
    (C A D : ℝ) (n : ℕ) (y : List β) :
    wordSum n (fun x => iidWordWeight π x * noRebirthKernel P C A D x y) =
      (C * A ^ y.length * D ^ (n - y.length)) *
        (n.choose y.length : ℝ) * iidWordWeight ν y := by
  by_cases hm : y.length ≤ n
  · calc
      _ = wordSum n (fun x => (C * A ^ y.length * D ^ (n - y.length)) *
          (iidWordWeight π x * subseqScore P x y)) := by
        apply wordSum_congr
        intro x hx
        simp only [noRebirthKernel, subsetWeight, hx, if_pos hm]
        ring
      _ = (C * A ^ y.length * D ^ (n - y.length)) *
          wordSum n (fun x => iidWordWeight π x * subseqScore P x y) :=
            wordSum_scale _ _ _
      _ = _ := by rw [iid_input_subseqScore π ν P hπ hmap]; ring
  · have hlt : n < y.length := Nat.lt_of_not_ge hm
    have hz : wordSum n (fun x => iidWordWeight π x * noRebirthKernel P C A D x y) = 0 := by
      calc
        _ = wordSum n (fun _ : List α => (0 : ℝ)) := by
          apply wordSum_congr
          intro x hx
          simp [noRebirthKernel, subsetWeight, hx, hm]
        _ = 0 := wordSum_zero n
    rw [hz, Nat.choose_eq_zero_of_lt hlt]
    simp

/-- Full word-valued stationary eigenlaw: both ancestral length and ancestral
letters are actually summed. -/
theorem iid_binomial_noRebirth_eigen {α β : Type*} [Fintype α]
    (π : α → ℝ) (ν : β → ℝ) (P : α → β → ℝ)
    (hπ : ∑ a : α, π a = 1) (hmap : ∀ b, ∑ a : α, π a * P a b = ν b)
    (L : ℕ) (p C A D : ℝ) (hAD : 1 - p + p * D = A * (1 - p))
    (y : List β) (hy : y.length ≤ L) :
    (∑ n ∈ Finset.range (L + 1), wordSum n (fun x =>
      equilibriumWordMass (binomialLength L p) π x * noRebirthKernel P C A D x y)) =
      (C * A ^ L) * equilibriumWordMass (binomialLength L p) ν y := by
  have hterm (n : ℕ) :
      wordSum n (fun x => equilibriumWordMass (binomialLength L p) π x *
        noRebirthKernel P C A D x y) =
      (binomialLength L p n * (n.choose y.length : ℝ) *
        (C * A ^ y.length * D ^ (n - y.length))) * iidWordWeight ν y := by
    calc
      _ = wordSum n (fun x => binomialLength L p n *
          (iidWordWeight π x * noRebirthKernel P C A D x y)) := by
        apply wordSum_congr
        intro x hx
        simp only [equilibriumWordMass, hx]
        ring
      _ = binomialLength L p n *
          wordSum n (fun x => iidWordWeight π x * noRebirthKernel P C A D x y) :=
            wordSum_scale _ _ _
      _ = _ := by rw [iid_input_noRebirth_length π ν P hπ hmap]; ring
  simp_rw [hterm]
  rw [← Finset.sum_mul, binomial_thinning_eigen L y.length hy p C A D hAD]
  simp only [equilibriumWordMass]
  ring

end SequenceRebirth
