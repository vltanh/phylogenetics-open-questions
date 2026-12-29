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

/-- A Newton coefficient is positive precisely when its height can fit the
marks and its order is below the offset. There are no internal zeros. -/
theorem markCoefficient_pos_iff (s j : ℕ) (hs : 1≤s) :
    0 < markCoefficient s j ↔ s ≤ 2^j ∧ j < s := by
  rw [markCoefficient_eq]
  constructor
  · intro pos
    constructor
    · by_contra! outside
      have vanish : coefficient (slotSeq s) j=0 := by
        unfold coefficient
        apply Finset.sum_eq_zero
        intro i hi
        have bound : 2^i < s := lt_of_le_of_lt
          (Nat.pow_le_pow_right (by decide : 0<2) (by have := mem_range.mp hi; omega : i≤j)) outside
        simp [slotSeq,slotCount_beyond i s bound]
      linarith
    · by_contra! order
      rw [coefficient_zero_of_order slotLaw hs order] at pos
      exact lt_irrefl _ pos
  · rintro ⟨cap,order⟩
    rw [coefficient_eq]
    exact positive_difference slotLaw (fun _ _ => Nat.cast_nonneg _)
      (fun h u fit => by exact_mod_cast slotCount_pos h u fit) s j 0 order (by simpa using cap)

/-- Doubling the base power of two strictly increases the multiplicity at every
fixed feasible offset of at least two leaves. -/
theorem strict_offset_growth (s h : ℕ) (two : 2≤s) (cap : s≤2^h) :
    Nat.card (UnorderedMin (2^h+s)) < Nat.card (UnorderedMin (2^(h+1)+s)) := by
  have next : s≤2^(h+1) := cap.trans (Nat.pow_le_pow_right (by decide) (by omega))
  have step := positive_difference slotLaw (fun _ _ => Nat.cast_nonneg _)
    (fun u v fits => by exact_mod_cast slotCount_pos u v fits) s 1 h (by omega) next
  change 0 < (slotCount (h+1) s : ℚ) - slotCount h s at step
  rw [colless_minimizer_count h s cap,colless_minimizer_count (h+1) s next]
  exact_mod_cast (sub_pos.mp step)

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
