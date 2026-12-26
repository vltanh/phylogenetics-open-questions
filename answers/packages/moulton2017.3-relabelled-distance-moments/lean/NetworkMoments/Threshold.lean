module

public import NetworkMoments.Defs

@[expose] public section

namespace NetworkMoments

open Finset
noncomputable section
variable {α : Type*} [Fintype α] [DecidableEq α]

theorem mem_featureFamily (c : Finset α → ℕ) (A : Finset α) (k : ℕ) :
    (A,k) ∈ featureFamily c ↔ k < c A := by
  simp [featureFamily]

theorem sum_features (c : Finset α → ℕ) (f : Feature α → ℚ) :
    ∑ x ∈ featureFamily c, f x = ∑ A, ∑ k ∈ Finset.range (c A), f (A,k) := by
  classical
  unfold featureFamily
  rw [Finset.sum_biUnion]
  · apply Finset.sum_congr rfl
    intro A hA
    rw [Finset.sum_image]
    intro k hk l hl hkl
    exact congrArg Prod.snd hkl
  · intro A hA B hB hAB
    apply Finset.disjoint_left.mpr
    intro x hx hy
    obtain ⟨k, hk, hx⟩ := Finset.mem_image.mp hx
    obtain ⟨l, hl, hy⟩ := Finset.mem_image.mp hy
    exact hAB (congrArg Prod.fst (hx.trans hy.symm))

theorem card_features (c : Finset α → ℕ) :
    (featureFamily c).card = ∑ A, c A := by
  have h := sum_features c (fun _ => 1)
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one] at h
  exact_mod_cast h

omit [Fintype α] in
theorem matching_iff_partner (e : Equiv.Perm α) (x y : Feature α) :
    matching e x y ↔ y = (x.1.map e.symm.toEmbedding, x.2) := by
  constructor
  · rintro ⟨hk, hA⟩
    apply Prod.ext
    · exact e.finsetCongr.eq_symm_apply.mpr hA.symm
    · exact hk.symm
  · rintro rfl
    exact ⟨rfl, (e.finsetCongr.apply_symm_apply x.1).symm⟩

theorem overlap_features (c d : Finset α → ℕ) (e : Equiv.Perm α) :
    overlap (featureFamily c) (featureFamily d) e =
      ∑ A, (min (c A) (d (A.map e.symm.toEmbedding)) : ℚ) := by
  classical
  unfold overlap
  simp_rw [matching_iff_partner]
  simp only [Finset.sum_ite_eq', mem_featureFamily]
  rw [sum_features]
  apply Finset.sum_congr rfl
  intro A hA
  rw [Finset.sum_boole]
  have hf : (Finset.range (c A)).filter
      (fun k => k < d (A.map e.symm.toEmbedding)) =
      Finset.range (min (c A) (d (A.map e.symm.toEmbedding))) := by
    ext k
    simp [lt_min_iff]
  rw [hf, Finset.card_range, Nat.cast_min]

theorem abs_sub_nat (a b : ℕ) :
    |(a : ℚ) - b| = a + b - 2 * (min a b : ℕ) := by
  rcases le_total a b with h | h
  · have hq : (a : ℚ) ≤ b := by exact_mod_cast h
    rw [Nat.min_eq_left h, abs_of_nonpos (sub_nonpos.mpr hq)]
    ring
  · have hq : (b : ℚ) ≤ a := by exact_mod_cast h
    rw [Nat.min_eq_right h, abs_of_nonneg (sub_nonneg.mpr hq)]
    ring

/-- Literal multiset symmetric difference; every repeated cluster contributes its multiplicity. -/
theorem distance_is_multiset_RF (c d : Finset α → ℕ) (e : Equiv.Perm α) :
    distance (featureFamily c) (featureFamily d) e =
      ∑ A, |(c A : ℚ) - d (A.map e.symm.toEmbedding)| := by
  classical
  have hs : (∑ A : Finset α, (d (A.map e.symm.toEmbedding) : ℚ)) = ∑ A, (d A : ℚ) := by
    exact e.symm.finsetCongr.sum_comp (fun A => (d A : ℚ))
  simp_rw [abs_sub_nat]
  rw [distance, card_features, card_features, overlap_features]
  simp only [Nat.cast_sum, Finset.sum_sub_distrib, Finset.sum_add_distrib,
    Finset.mul_sum, hs, Nat.cast_min]

end
end NetworkMoments
