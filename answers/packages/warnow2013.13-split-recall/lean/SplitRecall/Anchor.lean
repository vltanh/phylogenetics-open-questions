module

public import SplitRecall.Decision

open scoped Classical

@[expose] public section

namespace SplitRecallResult

open SplitRecall Finset

theorem anchored_recovery_exact (r p h length : ℕ) (hr : 0 < r) (theta delta : ℝ)
    (ht : 0 < theta) (ht' : theta < 1) (_hδ : 0 < delta)
    (hk : 4 * r * (1 + theta ^ 2 * ∑ i ∈ Finset.range h, (2 * theta ^ 2)^i) ≤
      delta * length * (theta ^ (r + 2) * (1 - theta)) ^ 2 * (2 * theta ^ 2) ^ h) :
    ∃ E : Estimator Bool r p h length (Fin r → Bool),
      (∀ bits, E.report bits = fullSplits bits) ∧
      ∀ bits, 1 - delta ≤ success uniformBit (cfn theta) 1 E bits := by
  let E := decoder theta r p h length
  refine ⟨E,fun _ => rfl,?_⟩
  intro bits
  let a := leafLaw (p := p) (h := h) uniformBit (cfn theta) bits
  let w := alignmentLaw (p := p) (h := h) (length := length) uniformBit (cfn theta) bits
  have st := cfn_stationary ht ht'
  have va := leaf_valid st r p h bits
  have vw := alignment_valid st bits p h length
  let J (x : Alignment Bool r p h length) (j : Fin r) := fluctuation a (markerScore j) x ^ 2
  have e (j : Fin r) :
      avg w (fun x => J x j) ≤ (length : ℝ) * (2^h * varianceFactor theta h) := by
    have z : avg a (fun y => markerScore j y ^ 2) = 2^h * varianceFactor theta h :=
      (marker_score_exact r p h theta ht ht' j bits).2
    rw [← z]
    exact sample_variance va _ _
  have k := avg_le vw (fun x => loss_point ht ht' hr bits x)
  rw [avg_mul,avg_sub,avg_const vw,avg_mul,avg_sum] at k
  have upper := sum_le_sum (s := univ) fun j _ => e j
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at upper
  have g := k.trans (mul_le_mul_of_nonneg_left upper (by norm_num : (0 : ℝ) ≤ 4))
  have R : 0 < (r : ℝ) := by exact_mod_cast hr
  have v : 0 < varianceFactor theta h := by unfold varianceFactor; positivity
  change 4 * (r : ℝ) * varianceFactor theta h ≤ _ at hk
  have lp : 0 < (length : ℝ) := by
    by_contra! n
    have l := le_antisymm n (Nat.cast_nonneg _)
    rw [l] at hk
    have pos : 0 < 4 * (r : ℝ) * varianceFactor theta h := by positivity
    linarith
  have a0 := sub_pos.mpr ht'
  have sep : 0 < separation r h theta := by unfold separation; positivity
  have d : 4 * ((r : ℝ) * (length * (2^h * varianceFactor theta h))) ≤
      ((length : ℝ) * separation r h theta)^2 * delta := by
    have z := mul_le_mul_of_nonneg_left hk (by positivity : 0 ≤ (length : ℝ)*2^h)
    unfold separation
    simp only [mul_pow] at z ⊢
    rw [← pow_mul theta 2 h,mul_comm 2 h,pow_mul] at z
    linarith only [z]
  have bound := le_of_mul_le_mul_left (g.trans d)
    (sq_pos_of_pos (mul_pos lp sep))
  rw [success_avg]
  exact sub_le_comm.mp bound

theorem anchored_recovery (r p h length : ℕ) (hr : 0 < r) (theta delta : ℝ)
    (ht : 0 < theta) (ht' : 2 * theta ^ 2 < 1) (hδ : 0 < delta) (_hδ' : delta < 1)
    (hk : 4 * r * (1 + theta ^ 2 / (1 - 2 * theta ^ 2)) ≤
      delta * length * (theta ^ (r + 2) * (1 - theta)) ^ 2 * (2 * theta ^ 2) ^ h) :
    ∃ E : Estimator Bool r p h length (Fin r → Bool),
      (∀ bits, E.report bits = fullSplits bits) ∧
      ∀ bits, 1 - delta ≤ success uniformBit (cfn theta) 1 E bits := by
  have u : theta < 1 := by nlinarith
  apply anchored_recovery_exact r p h length hr theta delta ht u hδ
  exact (mul_le_mul_of_nonneg_left (factor_le h ht') (by positivity : 0 ≤ 4*(r : ℝ))).trans hk

end SplitRecallResult
