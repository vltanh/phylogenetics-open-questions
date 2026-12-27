import QuartetKmer.AllKGeometry

/-! Strict derivatives of the exact finite-k signal charts. -/

noncomputable section
open scoped BigOperators
namespace QuartetKmer

private def coord (i : Fin 6) : E →L[ℝ] ℝ := ContinuousLinearMap.proj i

private def edgeAt (cross : Bool) (i j : Fin 6) (p : E) : ℝ :=
  p i*p j*(if cross then 1-p 4 else 1)

private def edgeDerivAt (e : ℝ) (cross : Bool) (i j : Fin 6) : E →L[ℝ] ℝ :=
  starAt e i • coord j + starAt e j • coord i -
    (if cross then (starAt e i*starAt e j) • coord 4 else 0)

private theorem edgeAt_hasStrictFDerivAt (e : ℝ) (cross : Bool) (i j : Fin 6) :
    HasStrictFDerivAt (edgeAt cross i j) (edgeDerivAt e cross i j) (starAt e) := by
  have h := (hasStrictFDerivAt_apply (𝕜 := ℝ) i (starAt e)).mul
    (hasStrictFDerivAt_apply (𝕜 := ℝ) j (starAt e))
  cases cross with
  | false =>
    convert h using 1 <;> ext v <;> simp [edgeAt, edgeDerivAt, coord]
  | true =>
    have hh := h.mul ((hasStrictFDerivAt_apply (𝕜 := ℝ) (4 : Fin 6)
      (starAt e)).const_sub 1)
    convert hh using 1 <;> ext v <;>
      simp [edgeAt, edgeDerivAt, coord, starAt] <;> ring

private theorem merTerm_hasStrictFDerivAt
    {X : E → ℝ} {X' : E →L[ℝ] ℝ} {p : E}
    (hX : HasStrictFDerivAt X X' p) (hp : p 5 = 1) (k j : ℕ) :
    HasStrictFDerivAt
      (fun q => merCoefficient k j * (X q)^(j+1) / (1+(j+1 : ℝ)*q 5))
      (((merCoefficient k j*(j+1 : ℝ)/(j+2 : ℝ))*(X p)^j) • X' +
       ((-(merCoefficient k j*(j+1 : ℝ))/(j+2 : ℝ)^2)*(X p)^(j+1)) • coord 5) p := by
  have hs := hasStrictFDerivAt_apply (𝕜 := ℝ) (5 : Fin 6) p
  have hden := (hasStrictFDerivAt_const (1 : ℝ) p).add (hs.const_mul (j+1 : ℝ))
  have hne : 1+(j+1 : ℝ)*p 5 ≠ 0 := by rw [hp]; positivity
  have hi := (hasStrictDerivAt_inv hne).comp_hasStrictFDerivAt p hden
  have h := ((hX.pow (j+1)).const_mul (merCoefficient k j)).mul hi
  have hj : (j : ℝ)+2 ≠ 0 := by positivity
  have hj' : 1+((j : ℝ)+1) ≠ 0 := by positivity
  convert h using 1 <;> ext v <;>
    simp [div_eq_mul_inv, Function.comp_def, hp, coord, nsmul_eq_mul,
      Nat.cast_add, Nat.cast_one] <;> field_simp [hj,hj'] <;> ring

theorem merSignal_hasStrictFDerivAt
    {X : E → ℝ} {X' : E →L[ℝ] ℝ} {p : E}
    (hX : HasStrictFDerivAt X X' p) (hp : p 5 = 1) (k : ℕ) :
    HasStrictFDerivAt (fun q => merSignal k (q 5) (X q))
      (slopeX k (X p) • X' + (X p*slopeS k (X p)) • coord 5) p := by
  have h : HasStrictFDerivAt (fun q => merSignal k (q 5) (X q))
      (∑ j ∈ Finset.range k,
        (((merCoefficient k j*(j+1 : ℝ)/(j+2 : ℝ))*(X p)^j) • X' +
         ((-(merCoefficient k j*(j+1 : ℝ))/(j+2 : ℝ)^2)*(X p)^(j+1)) • coord 5)) p :=
    HasStrictFDerivAt.fun_sum (fun j _ => merTerm_hasStrictFDerivAt hX hp k j)
  apply h.congr_fderiv
  ext v
  simp only [ContinuousLinearMap.sum_apply, ContinuousLinearMap.add_apply,
    ContinuousLinearMap.smul_apply, smul_eq_mul, slopeX, slopeS,
    Finset.sum_mul, Finset.mul_sum]
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  simp only [coord, ContinuousLinearMap.proj_apply, pow_succ]
  ring

private theorem slope_denominators {k : ℕ} (hk : 0 < k) (e : ℝ) :
    slopeX k (2*e^2) ≠ 0 ∧ slopeX k (3*e^2) ≠ 0 ∧
    slopeX k (4*e^2) ≠ 0 ∧ slopeX k (6*e^2) ≠ 0 ∧
    slopeX k (8*e^2) ≠ 0 ∧ slopeX k (12*e^2) ≠ 0 := by
  repeat' constructor
  all_goals exact ne_of_gt (slopeX_pos hk (by positivity))

theorem merJacobian12_apply {k : ℕ} (hk : 0 < k) {e : ℝ} (he : e ≠ 0) (v : E) :
    merJacobian12 k e v =
    ![slopeX k (2*e^2)*(2*e*v 0+e*v 1) + 2*e^2*slopeS k (2*e^2)*v 5,
      slopeX k (3*e^2)*(3*e*v 0+e*v 2-3*e^2*v 4) + 3*e^2*slopeS k (3*e^2)*v 5,
      slopeX k (4*e^2)*(4*e*v 0+e*v 3-4*e^2*v 4) + 4*e^2*slopeS k (4*e^2)*v 5,
      slopeX k (6*e^2)*(3*e*v 1+2*e*v 2-6*e^2*v 4) + 6*e^2*slopeS k (6*e^2)*v 5,
      slopeX k (8*e^2)*(4*e*v 1+2*e*v 3-8*e^2*v 4) + 8*e^2*slopeS k (8*e^2)*v 5,
      slopeX k (12*e^2)*(4*e*v 2+3*e*v 3) + 12*e^2*slopeS k (12*e^2)*v 5] := by
  obtain ⟨h2,h3,h4,h6,h8,h12⟩ := slope_denominators hk e
  ext i
  fin_cases i <;>
    simp [merJacobian12, observationScale_apply, normal12_apply, relativeScale_apply,
      populationVector, populationRatio, starProducts] <;>
    field_simp [he,h2,h3,h4,h6,h8,h12] <;> ring

theorem merJacobian14_apply {k : ℕ} (hk : 0 < k) {e : ℝ} (he : e ≠ 0) (v : E) :
    merJacobian14 k e v =
    ![slopeX k (2*e^2)*(2*e*v 0+e*v 1-2*e^2*v 4) + 2*e^2*slopeS k (2*e^2)*v 5,
      slopeX k (3*e^2)*(3*e*v 0+e*v 2-3*e^2*v 4) + 3*e^2*slopeS k (3*e^2)*v 5,
      slopeX k (4*e^2)*(4*e*v 0+e*v 3) + 4*e^2*slopeS k (4*e^2)*v 5,
      slopeX k (6*e^2)*(3*e*v 1+2*e*v 2) + 6*e^2*slopeS k (6*e^2)*v 5,
      slopeX k (8*e^2)*(4*e*v 1+2*e*v 3-8*e^2*v 4) + 8*e^2*slopeS k (8*e^2)*v 5,
      slopeX k (12*e^2)*(4*e*v 2+3*e*v 3-12*e^2*v 4) + 12*e^2*slopeS k (12*e^2)*v 5] := by
  obtain ⟨h2,h3,h4,h6,h8,h12⟩ := slope_denominators hk e
  ext i
  fin_cases i <;>
    simp [merJacobian14, observationScale_apply, normal14_apply, relativeScale_apply,
      populationVector, populationRatio, starProducts] <;>
    field_simp [he,h2,h3,h4,h6,h8,h12] <;> ring

theorem merChart12_hasStrictFDerivAt {k : ℕ} (hk : 0 < k) {e : ℝ} (he : 0 < e) :
    HasStrictFDerivAt (merChart12 k) (merJacobian12 k e).toContinuousLinearMap (starAt e) := by
  apply hasStrictFDerivAt_pi'.2
  intro i
  fin_cases i
  · have H := merSignal_hasStrictFDerivAt (edgeAt_hasStrictFDerivAt e false 0 1) (by simp [starAt]) k
    convert H using 1 <;> ext v <;>
      simp [merChart12, path12, edgeAt, merJacobian12_apply hk he.ne',
        edgeDerivAt, coord, starAt, pow_two, mul_assoc, mul_left_comm, mul_comm] <;>
      ring_nf <;> simp
  · have H := merSignal_hasStrictFDerivAt (edgeAt_hasStrictFDerivAt e true 0 2) (by simp [starAt]) k
    convert H using 1 <;> ext v <;>
      simp [merChart12, path12, edgeAt, merJacobian12_apply hk he.ne',
        edgeDerivAt, coord, starAt, pow_two, mul_assoc, mul_left_comm, mul_comm] <;>
      ring_nf <;> simp
  · have H := merSignal_hasStrictFDerivAt (edgeAt_hasStrictFDerivAt e true 0 3) (by simp [starAt]) k
    convert H using 1 <;> ext v <;>
      simp [merChart12, path12, edgeAt, merJacobian12_apply hk he.ne',
        edgeDerivAt, coord, starAt, pow_two, mul_assoc, mul_left_comm, mul_comm] <;>
      ring_nf <;> simp
  · have H := merSignal_hasStrictFDerivAt (edgeAt_hasStrictFDerivAt e true 1 2) (by simp [starAt]) k
    convert H using 1 <;> ext v <;>
      simp [merChart12, path12, edgeAt, merJacobian12_apply hk he.ne',
        edgeDerivAt, coord, starAt, pow_two, mul_assoc, mul_left_comm, mul_comm] <;>
      ring_nf <;> simp
  · have H := merSignal_hasStrictFDerivAt (edgeAt_hasStrictFDerivAt e true 1 3) (by simp [starAt]) k
    convert H using 1 <;> ext v <;>
      simp [merChart12, path12, edgeAt, merJacobian12_apply hk he.ne',
        edgeDerivAt, coord, starAt, pow_two, mul_assoc, mul_left_comm, mul_comm] <;>
      ring_nf <;> simp
  · have H := merSignal_hasStrictFDerivAt (edgeAt_hasStrictFDerivAt e false 2 3) (by simp [starAt]) k
    convert H using 1 <;> ext v <;>
      simp [merChart12, path12, edgeAt, merJacobian12_apply hk he.ne',
        edgeDerivAt, coord, starAt, pow_two, mul_assoc, mul_left_comm, mul_comm] <;>
      ring_nf <;> simp

theorem merChart14_hasStrictFDerivAt {k : ℕ} (hk : 0 < k) {e : ℝ} (he : 0 < e) :
    HasStrictFDerivAt (merChart14 k) (merJacobian14 k e).toContinuousLinearMap (starAt e) := by
  apply hasStrictFDerivAt_pi'.2
  intro i
  fin_cases i
  · have H := merSignal_hasStrictFDerivAt (edgeAt_hasStrictFDerivAt e true 0 1) (by simp [starAt]) k
    convert H using 1 <;> ext v <;>
      simp [merChart14, path14, edgeAt, merJacobian14_apply hk he.ne',
        edgeDerivAt, coord, starAt, pow_two, mul_assoc, mul_left_comm, mul_comm] <;>
      ring_nf <;> simp
  · have H := merSignal_hasStrictFDerivAt (edgeAt_hasStrictFDerivAt e true 0 2) (by simp [starAt]) k
    convert H using 1 <;> ext v <;>
      simp [merChart14, path14, edgeAt, merJacobian14_apply hk he.ne',
        edgeDerivAt, coord, starAt, pow_two, mul_assoc, mul_left_comm, mul_comm] <;>
      ring_nf <;> simp
  · have H := merSignal_hasStrictFDerivAt (edgeAt_hasStrictFDerivAt e false 0 3) (by simp [starAt]) k
    convert H using 1 <;> ext v <;>
      simp [merChart14, path14, edgeAt, merJacobian14_apply hk he.ne',
        edgeDerivAt, coord, starAt, pow_two, mul_assoc, mul_left_comm, mul_comm] <;>
      ring_nf <;> simp
  · have H := merSignal_hasStrictFDerivAt (edgeAt_hasStrictFDerivAt e false 1 2) (by simp [starAt]) k
    convert H using 1 <;> ext v <;>
      simp [merChart14, path14, edgeAt, merJacobian14_apply hk he.ne',
        edgeDerivAt, coord, starAt, pow_two, mul_assoc, mul_left_comm, mul_comm] <;>
      ring_nf <;> simp
  · have H := merSignal_hasStrictFDerivAt (edgeAt_hasStrictFDerivAt e true 1 3) (by simp [starAt]) k
    convert H using 1 <;> ext v <;>
      simp [merChart14, path14, edgeAt, merJacobian14_apply hk he.ne',
        edgeDerivAt, coord, starAt, pow_two, mul_assoc, mul_left_comm, mul_comm] <;>
      ring_nf <;> simp
  · have H := merSignal_hasStrictFDerivAt (edgeAt_hasStrictFDerivAt e true 2 3) (by simp [starAt]) k
    convert H using 1 <;> ext v <;>
      simp [merChart14, path14, edgeAt, merJacobian14_apply hk he.ne',
        edgeDerivAt, coord, starAt, pow_two, mul_assoc, mul_left_comm, mul_comm] <;>
      ring_nf <;> simp

end QuartetKmer
