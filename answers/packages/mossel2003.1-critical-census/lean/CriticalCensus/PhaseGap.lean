module

public import CriticalCensus.CenterBlock
public import CriticalCensus.Dispersion
public import CriticalCensus.WaveBounds

@[expose] public noncomputable section

namespace CriticalCensus

open MeasureTheory

private theorem wave_sub_norm (x y : ℝ) : ‖wave (x-y) - 1‖ = ‖wave x - wave y‖ := by
  calc
    _ = ‖(wave (x-y) - 1) * wave y‖ := by rw [norm_mul, wave_norm, mul_one]
    _ = _ := by rw [sub_mul, ← wave_add, sub_add_cancel, one_mul]

private theorem wave_sum_sq (x y : ℝ) :
    ‖wave (x+y) - 1‖^2 ≤ 2 * (‖wave x - 1‖^2 + ‖wave y - 1‖^2) := by
  have ht := norm_sub_le_norm_sub_add_norm_sub (wave (x+y)) (wave y) 1
  rw [← wave_sub_norm, add_sub_cancel_right] at ht
  exact (pow_le_pow_left₀ (norm_nonneg _) ht 2).trans add_sq_le

private theorem gap_nonneg {d : ℕ} (L : Frame d) (s : ℝ) (P : Block d) (t : Vec d) :
    0 ≤ 1 - ‖phi L s P t‖^2 := by
  have h : ‖phi L s P t‖ ≤ 1 := by
    simpa only [phi, wave_norm, P.avg_const] using P.norm_cavg (fun y => wave (angle L s P t y))
  exact sub_nonneg.mpr (by simpa only [one_pow] using pow_le_pow_left₀ (norm_nonneg _) h 2)

private def gridAngle {d : ℕ} (L : Frame d) (s : ℝ) (t : Vec d) : (Fin d → ℤ) →+ ℝ where
  toFun v := dotProduct t (L (s⁻¹ • realPoint v))
  map_zero' := by
    have hz : realPoint (d := d) 0 = 0 := by ext; simp [realPoint]
    simp [hz]
  map_add' x y := by
    have hadd : realPoint (x+y) = realPoint x + realPoint y := by ext; simp [realPoint]
    rw [hadd, smul_add, map_add, dotProduct_add]

private theorem group_gap {d : ℕ} {S : Set (Fin d → ℤ)} (L : Frame d) (s : ℝ)
    (hz : 0 ∈ S) {P : Block d} (hP : ∀ v ∈ S, ∃ y ∈ P.support, v = projected y)
    (v : Fin d → ℤ) (hv : v ∈ AddSubgroup.closure S) :
    ∃ K : ℝ, 0 < K ∧ ∀ t, ‖wave (gridAngle L s t v) - 1‖^2 ≤ K * (1 - ‖phi L s P t‖^2) := by
  induction hv using AddSubgroup.closure_induction with
  | mem v hv =>
    obtain ⟨x, hx, rfl⟩ := hP v hv
    obtain ⟨y, hy, hy0⟩ := hP 0 hz
    refine ⟨2 / P.weight x + 2 / P.weight y,
      add_pos (div_pos zero_lt_two (P.pos x hx)) (div_pos zero_lt_two (P.pos y hy)), fun t => ?_⟩
    have hang : gridAngle L s t (projected x) = angle L s P t x - angle L s P t y := by
      rw [angle, angle, ← dotProduct_sub, ← map_sub, fluctuation, fluctuation,
        sub_sub_sub_cancel_right, map_sub, dotProduct_sub]
      change _ = gridAngle L s t (projected x) - gridAngle L s t (projected y)
      rw [← hy0, map_zero, sub_zero]
    rw [hang, wave_sub_norm]
    exact two_atoms P hx hy (fun u => wave (angle L s P t u)) (fun _ => wave_norm _)
  | zero =>
    refine ⟨1, zero_lt_one, fun t => ?_⟩
    simpa [wave_zero] using gap_nonneg L s P t
  | add x y _ _ ihx ihy =>
    obtain ⟨A, hA, hx⟩ := ihx
    obtain ⟨B, hB, hy⟩ := ihy
    refine ⟨2 * (A+B), by positivity, fun t => ?_⟩
    rw [map_add, mul_assoc, add_mul]
    exact (wave_sum_sq _ _).trans
      (mul_le_mul_of_nonneg_left (add_le_add (hx t) (hy t)) zero_le_two)
  | neg x _ ih =>
    obtain ⟨A, hA, hx⟩ := ih
    refine ⟨A, hA, fun t => ?_⟩
    rw [map_neg, ← zero_sub, wave_sub_norm, wave_zero, norm_sub_rev]
    exact hx t

theorem phase_gap {d : ℕ} {S : Set (Fin d → ℤ)} {L : Frame d} {s : ℝ}
    (hd : 0 < d) (hs : 0 < s) (hl : latticeFrame S L) (hz : 0 ∈ S)
    {P : Block d} (hP : ∀ v ∈ S, ∃ y ∈ P.support, v = projected y) :
    ∃ K : ℝ, 0 < K ∧ ∀ t, inDomain s t →
      ‖t‖^2 ≤ K * (1 - ‖phi L s P t‖^2) := by
  have hcoord (i : Fin d) :
      ∃ C : ℝ, 0 < C ∧ ∀ t, inDomain s t → ‖t i‖^2 ≤ C * (1 - ‖phi L s P t‖^2) := by
    have he : realPoint (Pi.single i 1) = Pi.single i 1 := by
      ext j
      simp [realPoint, Pi.single_apply]
    obtain ⟨v, hv, heq⟩ := (hl (L.symm (Pi.single i 1))).mpr
      ⟨Pi.single i 1, (L.apply_symm_apply _).trans he.symm⟩
    obtain ⟨K, hK, hgap⟩ := group_gap L s hz hP v hv
    refine ⟨s^2 * K, by positivity, fun t ht => ?_⟩
    have hang : gridAngle L s t v = (s⁻¹ • t) i := by
      change dotProduct t (L (s⁻¹ • realPoint v)) = _
      rw [map_smul, heq, L.apply_symm_apply, dotProduct_smul, dotProduct_single, mul_one]
      rfl
    have hch := wave_chord ((s⁻¹ • t) i) (ht i)
    have hsmall : ‖t i‖ ≤ s * ‖wave (gridAngle L s t v) - 1‖ := by
      rw [hang]
      calc
        _ = s * |(s⁻¹ • t) i| := by
          rw [Pi.smul_apply, smul_eq_mul, abs_mul, abs_of_pos (inv_pos.mpr hs),
            mul_inv_cancel_left₀ hs.ne', Real.norm_eq_abs]
        _ ≤ _ := mul_le_mul_of_nonneg_left
          ((le_mul_of_one_le_left (abs_nonneg _) (by norm_num : (1:ℝ) ≤ 4)).trans hch) hs.le
    refine (pow_le_pow_left₀ (norm_nonneg _) hsmall 2).trans ?_
    rw [mul_pow, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hgap t) (sq_nonneg _)
  choose C hC hbound using hcoord
  have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  obtain ⟨i, _, hi⟩ := Finset.exists_max_image Finset.univ C Finset.univ_nonempty
  refine ⟨C i, hC i, fun t ht => ?_⟩
  obtain ⟨j, _, hj⟩ := Finset.exists_max_image Finset.univ (fun a => ‖t a‖) Finset.univ_nonempty
  have htj : ‖t‖ ≤ ‖t j‖ :=
    (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun a => hj a (Finset.mem_univ a)
  exact (pow_le_pow_left₀ (norm_nonneg _) htj 2).trans ((hbound j t ht).trans
    (mul_le_mul_of_nonneg_right (hi j (Finset.mem_univ j)) (gap_nonneg L s P t)))

end CriticalCensus
