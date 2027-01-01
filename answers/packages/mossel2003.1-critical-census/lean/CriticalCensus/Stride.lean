module

public import CriticalCensus.Defs

@[expose] public noncomputable section

namespace CriticalCensus

/-- Spectral mapping puts the roots in the closed unit disk, so the Mahler measure is one. -/
private theorem stride_coeff_bound {d : ℕ} (hd : 0 < d) (B : Channel d)
    (hs : spectralBound B) (s i : ℕ) :
    ‖(B ^ s).charpoly.coeff i‖ ≤ (2 : ℝ) ^ d := by
  let A := B.map Complex.ofRealHom
  have : Nonempty (Fin d) := Fin.pos_iff_nonempty.mp hd
  have hne := spectrum.nonempty_of_isAlgClosed_of_finiteDimensional ℂ A
  have hM : (A ^ s).charpoly.mahlerMeasure = 1 := by
    rw [Polynomial.mahlerMeasure_eq_leadingCoeff_mul_prod_roots,
      (A ^ s).charpoly_monic.leadingCoeff, norm_one, one_mul]
    apply Multiset.prod_eq_one
    intro x hx
    obtain ⟨z, hz, rfl⟩ := Multiset.mem_map.mp hx
    have hroot := Matrix.mem_spectrum_of_isRoot_charpoly (Polynomial.mem_roots'.mp hz).2
    rw [spectrum.map_pow_of_nonempty hne] at hroot
    obtain ⟨w, hw, rfl⟩ := hroot
    apply max_eq_left
    rw [norm_pow]
    exact pow_le_one₀ (norm_nonneg w) (hs w hw)
  have h := Polynomial.norm_coeff_le_choose_mul_mahlerMeasure i (A ^ s).charpoly
  rw [hM, mul_one, Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin] at h
  dsimp only [A] at h
  rw [← Matrix.map_pow, Matrix.charpoly_map, Polynomial.coeff_map,
    Complex.ofRealHom_eq_coe, Complex.norm_real] at h
  exact h.trans (by exact_mod_cast Nat.choose_le_two_pow d i)

private theorem stride_recurrence {d s n : ℕ} (B : Channel d) (hn : d * s ≤ n) (v : Vec d) :
    (B ^ n).mulVec v = -(∑ p ∈ Finset.range d,
      (B ^ s).charpoly.coeff (d - 1 - p) • (B ^ (n - (p + 1) * s)).mulVec v) := by
  have h := Matrix.aeval_self_charpoly (B ^ s)
  rw [Polynomial.aeval_eq_sum_range, Finset.sum_range_succ,
    (B ^ s).charpoly_monic.coeff_natDegree, one_smul, Matrix.charpoly_natDegree_eq_dim,
    Fintype.card_fin, add_eq_zero_iff_eq_neg', ← Finset.sum_range_reflect] at h
  calc
    _ = ((B ^ s) ^ d * B ^ (n - d * s)).mulVec v := by
      rw [← pow_mul, Nat.mul_comm s d, ← pow_add, Nat.add_sub_of_le hn]
    _ = _ := by
      rw [h, neg_mul, Finset.sum_mul, Matrix.neg_mulVec, Matrix.sum_mulVec]
      congr 1
      apply Finset.sum_congr rfl
      intro p hp
      have hp' : (p + 1) * s ≤ d * s := Nat.mul_le_mul_right s (Finset.mem_range.mp hp)
      rw [smul_mul_assoc, Matrix.smul_mulVec, ← pow_mul, ← pow_add, Nat.mul_comm s,
        Nat.sub_sub, Nat.add_comm 1 p, Nat.sub_mul,
        Nat.add_comm (d * s - _) _, ← Nat.add_sub_assoc hp', Nat.sub_add_cancel hn]

private theorem stride_sum_sq {d : ℕ} (c : ℕ → ℝ) (hc : ∀ p, ‖c p‖ ≤ (2 : ℝ) ^ d)
    (w : ℕ → Vec d) :
    ‖∑ p ∈ Finset.range d, c p • w p‖ ^ 2 ≤
      ((d : ℝ) * ((2 : ℝ) ^ d) ^ 2) * ∑ p ∈ Finset.range d, ‖w p‖ ^ 2 := by
  calc
    _ ≤ (∑ p ∈ Finset.range d, ‖c p‖ * ‖w p‖) ^ 2 := by
      apply pow_le_pow_left₀ (norm_nonneg _)
      exact (norm_sum_le _ _).trans_eq (by simp only [norm_smul])
    _ ≤ (∑ p ∈ Finset.range d, ‖c p‖ ^ 2) * ∑ p ∈ Finset.range d, ‖w p‖ ^ 2 :=
      Finset.sum_mul_sq_le_sq_mul_sq _ _ _
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      calc
        _ ≤ ∑ _p ∈ Finset.range d, ((2 : ℝ) ^ d) ^ 2 :=
          Finset.sum_le_sum fun p _ ↦ pow_le_pow_left₀ (norm_nonneg _) (hc p) _
        _ = _ := by simp

/-- **Lemma 2** (`lem:stride`). Uniform bound on a power in terms of powers at an arbitrary stride. -/
theorem stride_control {d : ℕ} (hd : 0 < d) (B : Channel d) (hs : spectralBound B) :
    ∃ D : ℝ, 0 < D ∧ ∀ s n : ℕ, d * s ≤ n → ∀ v : Vec d,
      ‖(B ^ n).mulVec v‖ ^ 2 ≤
        D * ∑ p ∈ Finset.range d, ‖(B ^ (n - (p+1)*s)).mulVec v‖ ^ 2 := by
  refine ⟨(d : ℝ) * ((2 : ℝ) ^ d) ^ 2, by positivity, ?_⟩
  intro s n hn v
  rw [stride_recurrence B hn v, norm_neg]
  exact stride_sum_sq (fun p ↦ (B ^ s).charpoly.coeff (d - 1 - p))
    (fun p ↦ stride_coeff_bound hd B hs s _) (fun p ↦ (B ^ (n - (p + 1) * s)).mulVec v)

end CriticalCensus
