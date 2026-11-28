import PlacementBridge
import SlotWords
import PositiveCoefficients
import ClosedPolynomial

namespace CollessCounts
open Finset MvPolynomial

/-- Universal rational polynomial evaluated at (1,1,0,0,...). -/
noncomputable def markCoefficient (s j : ℕ) : ℚ :=
  aeval initialValue (deltaPoly^[j] (X s))

private theorem seq_zero (h : ℕ) : slotSeq 0 h=1 := by simp [slotSeq]
private theorem seq_base (s : ℕ) : slotSeq s 0=initialValue s := by
  simp [slotSeq,initialValue,slotCount_base]

theorem markCoefficient_eq (s j : ℕ) : markCoefficient s j = coefficient (slotSeq s) j :=
  polynomial_coefficient_eq slotLaw seq_zero seq_base s j

/-- Cardinality of the actual globally minimizing unordered rooted binary trees. -/
theorem minimizer_formula (h s : ℕ) (hs : 1≤s) (cap : s≤2^h) :
    (Nat.card (UnorderedMin (2^h+s)) : ℚ) =
      ∑ j ∈ range s, h.choose j • markCoefficient s j := by
  rw [colless_minimizer_count h s cap]
  exact closed_polynomial slotLaw seq_zero seq_base s h hs

theorem power_count (h : ℕ) : Nat.card (UnorderedMin (2^h)) = 1 := by
  simpa using colless_minimizer_count h 0 (Nat.zero_le _)

theorem reflected_count (h s : ℕ) (cap : s≤2^h) :
    Nat.card (UnorderedMin (2^h+s)) = Nat.card (UnorderedMin (2^(h+1)-s)) := by
  rw [show 2^(h+1)-s=2^h+(2^h-s) by rw [pow_succ]; omega,
    colless_minimizer_count h s cap,colless_minimizer_count h (2^h-s) (by omega)]
  exact slotCount_complement h s cap

theorem markCoefficient_nat (s j : ℕ) (hs : 1≤s) :
    ∃ a : ℕ, markCoefficient s j=(a:ℚ) := by
  rw [markCoefficient_eq]
  let z : ℤ := ∑ i ∈ range (j+1), ((-1:ℤ)^(j-i) * j.choose i) * (slotCount i s)
  have eq : coefficient (slotSeq s) j=(z:ℚ) := by
    simp [coefficient,slotSeq,z,Int.cast_sum,zsmul_eq_mul]
  have hn := coefficient_nonneg slotLaw (fun _ _ => Nat.cast_nonneg _) hs j
  rw [eq] at hn ⊢
  have hz : 0≤z := by exact_mod_cast hn
  exact ⟨z.toNat,by exact_mod_cast (Int.toNat_of_nonneg hz).symm⟩

theorem markCoefficient_top (s : ℕ) (hs : 1≤s) :
    0 < markCoefficient s (s-1) := by
  rw [markCoefficient_eq]
  exact leading_coefficient_pos slotLaw (fun _ _ => Nat.cast_nonneg _) s hs

/-- An elementary closed sum over bit vectors and binomial coefficients. -/
theorem minimizer_word_formula (h s : ℕ) (positive : 1≤s) (cap : s≤2^h) :
    (Nat.card (UnorderedMin (2^h+s)) : ℚ) =
      ∑ j ∈ range s, h.choose j • (∑ i ∈ range (j+1),
        ((-1:ℤ)^(j-i) * j.choose i) •
          ((∑ v : Fin (2^i) → Bool, if acceptsWord i s v then 1 else 0 : ℕ) : ℚ)) := by
  rw [colless_minimizer_count h s cap]
  exact slotCount_newton_words h s positive

/-- The cubic bound counts daughter pairs tested when forming the finite height table. -/
theorem pair_tests_bound (s : ℕ) :
    (s-1) * (∑ i ∈ range s, (i+1)/2) ≤ s^3 := by
  have bound : (∑ i ∈ range s, (i+1)/2) ≤ ∑ _i ∈ range s, s := by
    exact Finset.sum_le_sum fun i hi => by have := mem_range.mp hi; omega
  simp only [Finset.sum_const,Finset.card_range,smul_eq_mul] at bound
  simpa only [pow_succ,pow_zero,one_mul,mul_assoc] using Nat.mul_le_mul (Nat.sub_le s 1) bound

end CollessCounts
