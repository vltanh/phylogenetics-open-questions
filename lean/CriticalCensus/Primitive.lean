module

public import CriticalCensus.Columns
public import CriticalCensus.Stride
public import CriticalCensus.Stationary

@[expose] public noncomputable section

namespace CriticalCensus

open MeasureTheory

/-- **Lemma 4** (`lem:primitive`). A positive matrix power from irreducibility and the spectral bound. -/
theorem positive_power {d b : ℕ} {M : Channel (d+1)} {π : Vec (d+1)}
    (hd : 0 < d) (hb : 2 ≤ b) (hM : Stochastic M) (hi : IrreducibleChannel M)
    (hπ : Stationary M π) (hbound : Below b M) : Primitive M := by
  obtain ⟨D,hD,hstride⟩ := stride_control hd _ ((reduced_spectrum hb hM hi hπ).1 hbound)
  obtain ⟨j₀,_,hj₀⟩ := Finset.exists_min_image Finset.univ π Finset.univ_nonempty
  let δ := π j₀ / 3
  have hδ : 0 < δ := div_pos (hπ.1 _) (by norm_num)
  have hmin (j) : 2 * δ < π j := by
    unfold δ
    linarith [hj₀ j (Finset.mem_univ _), hπ.1 j₀]
  have hb' : 1 < (b:ℝ) := by exact_mod_cast (show 1 < b by omega)
  obtain ⟨k,hk⟩ := pow_unbounded_of_one_lt (D * d / δ^2) hb'
  let s := k+1
  let n := d * s
  have hsn : s ≤ n := Nat.le_mul_of_pos_left _ hd
  have hlarge : D * d < (b:ℝ)^s * δ^2 := (div_lt_iff₀ (by positivity : 0 < δ^2)).mp
    (hk.trans_le (pow_le_pow_right₀ hb'.le (by omega : k ≤ s)))
  have hsmall (j : Fin (d+1)) : ‖column M n j‖ < δ := by
    have hid (l : ℕ) : ‖((dual b M)^l).mulVec (column M 0 j)‖^2 =
        (b:ℝ)^l * ‖column M l j‖^2 := by
      rw [column_evolution b hM, norm_smul, Real.norm_of_nonneg (by positivity),
        mul_pow, ← pow_mul, Nat.mul_comm, pow_mul, Real.sq_sqrt (Nat.cast_nonneg _)]
    have hu (p : ℕ) : ‖((dual b M)^(n-(p+1)*s)).mulVec (column M 0 j)‖^2 ≤
        (b:ℝ)^(n-s) := by
      rw [hid]
      refine le_trans (mul_le_of_le_one_right (by positivity)
        (pow_le_one₀ (norm_nonneg _) (column_norm hM _ _) : ‖column M _ j‖^2 ≤ 1)) ?_
      exact pow_le_pow_right₀ hb'.le (Nat.sub_le_sub_left (Nat.le_mul_of_pos_left _ (by omega)) _)
    have h := hstride s n le_rfl (column M 0 j)
    rw [hid] at h
    have h' := h.trans (mul_le_mul_of_nonneg_left
      (Finset.sum_le_card_nsmul _ _ ((b:ℝ)^(n-s)) fun p _ => hu p) hD.le)
    rw [Finset.card_range, nsmul_eq_mul] at h'
    apply (sq_lt_sq₀ (norm_nonneg _) hδ.le).mp
    apply lt_of_mul_lt_mul_left _ (by positivity : 0 ≤ (b:ℝ)^n)
    apply lt_of_le_of_lt h'
    calc
      D * (d * (b:ℝ)^(n-s)) = ((b:ℝ)^(n-s)) * (D*d) := by ring
      _ < (b:ℝ)^(n-s) * ((b:ℝ)^s * δ^2) := by gcongr
      _ = (b:ℝ)^n * δ^2 := by rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel hsn]
  refine ⟨n, Nat.mul_pos hd (by unfold s; omega), ?_⟩
  intro i j
  have hdiff (a : Fin (d+1)) : |(M^n) a j - (M^n) (Fin.last d) j| ≤ δ := by
    refine Fin.lastCases ?_ (fun a => ?_) a
    · simpa using hδ.le
    · rw [← Real.norm_eq_abs]
      exact (norm_le_pi_norm (column M n j) a).trans (hsmall j).le
  have hav : π j ≤ (M^n) i j + 2 * δ := by
    calc
      π j = ∑ a, π a * (M^n) a j := (stationary_pow hπ n j).symm
      _ ≤ ∑ a, π a * ((M^n) i j + 2 * δ) := by
        refine Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_left ?_ (hπ.1 a).le
        linarith [(abs_le.mp (hdiff i)).1,(abs_le.mp (hdiff a)).2]
      _ = _ := by rw [← Finset.sum_mul, hπ.2.1, one_mul]
  linarith [hmin j]

end CriticalCensus
