module

public import QuartetKmer.AllKGeometry

@[expose] public section

noncomputable section
open scoped BigOperators
namespace QuartetKmer

private def coord (i : Fin 6) : E →L[ℝ] ℝ := ContinuousLinearMap.proj i

private def edgeAt (cross : Bool) (i j : Fin 6) (p : E) : ℝ :=
  p i*p j*(if cross then 1-p 4 else 1)

private def edgeDerivAt (s e : ℝ) (cross : Bool) (i j : Fin 6) : E →L[ℝ] ℝ :=
  starPoint s e i • coord j + starPoint s e j • coord i -
    (if cross then (starPoint s e i*starPoint s e j) • coord 4 else 0)

private theorem edgeAt_hasStrictFDerivAt (s e : ℝ) (cross : Bool) (i j : Fin 6) :
    HasStrictFDerivAt (edgeAt cross i j) (edgeDerivAt s e cross i j) (starPoint s e) := by
  have h := (hasStrictFDerivAt_apply (𝕜 := ℝ) i (starPoint s e)).mul
    (hasStrictFDerivAt_apply (𝕜 := ℝ) j (starPoint s e))
  cases cross with
  | false =>
    convert h using 1 <;> ext v <;> simp [edgeAt, edgeDerivAt, coord]
  | true =>
    have hh := h.mul ((hasStrictFDerivAt_apply (𝕜 := ℝ) (4 : Fin 6)
      (starPoint s e)).const_sub 1)
    convert hh using 1 <;> ext v <;>
      simp [edgeAt, edgeDerivAt, coord, starPoint]
    ring

private theorem merTerm_hasStrictFDerivAt
    {X : E → ℝ} {X' : E →L[ℝ] ℝ} {p : E}
    (hX : HasStrictFDerivAt X X' p) (hp : 0 < p 5) (k j : ℕ) :
    HasStrictFDerivAt
      (fun q => merCoefficient k j * (X q)^(j+1) / (1+(j+1 : ℝ)*q 5))
      (((merCoefficient k j*(j+1 : ℝ)/(1+(j+1 : ℝ)*p 5))*(X p)^j) • X' +
       ((-(merCoefficient k j*(j+1 : ℝ))/(1+(j+1 : ℝ)*p 5)^2)*(X p)^(j+1)) • coord 5) p := by
  have hs := hasStrictFDerivAt_apply (𝕜 := ℝ) (5 : Fin 6) p
  have hden := (hasStrictFDerivAt_const (1 : ℝ) p).add (hs.const_mul (j+1 : ℝ))
  have hne : 1+(j+1 : ℝ)*p 5 ≠ 0 := by positivity
  have hi := (hasStrictDerivAt_inv hne).comp_hasStrictFDerivAt p hden
  have h := ((hX.pow (j+1)).const_mul (merCoefficient k j)).mul hi
  convert h using 1 <;> ext v <;>
    simp [div_eq_mul_inv, Function.comp_def, coord, nsmul_eq_mul,
      Nat.cast_add, Nat.cast_one]
  field_simp [hne]
  ring

private theorem merSignal_hasStrictFDerivAt
    {X : E → ℝ} {X' : E →L[ℝ] ℝ} {p : E}
    (hX : HasStrictFDerivAt X X' p) (hp : 0 < p 5) (k : ℕ) :
    HasStrictFDerivAt (fun q => merSignal k (q 5) (X q))
      (slopeXAt (p 5) k (X p) • X' + (X p*slopeSAt (p 5) k (X p)) • coord 5) p := by
  have h : HasStrictFDerivAt (fun q => merSignal k (q 5) (X q))
      (∑ j ∈ Finset.range k,
        (((merCoefficient k j*(j+1 : ℝ)/(1+(j+1 : ℝ)*p 5))*(X p)^j) • X' +
         ((-(merCoefficient k j*(j+1 : ℝ))/(1+(j+1 : ℝ)*p 5)^2)*(X p)^(j+1)) • coord 5)) p :=
    HasStrictFDerivAt.fun_sum (fun j _ => merTerm_hasStrictFDerivAt hX hp k j)
  apply h.congr_fderiv
  ext v
  simp only [sum_apply, add_apply,
    smul_apply, smul_eq_mul, slopeXAt, slopeSAt,
    Finset.sum_mul, Finset.mul_sum]
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  simp only [coord, ContinuousLinearMap.proj_apply, pow_succ]
  ring

private theorem slope_denominators {s : ℝ} (hs : 0 < s) {k : ℕ} (hk : 0 < k) (e : ℝ) :
    slopeXAt s k (2*e^2) ≠ 0 ∧ slopeXAt s k (3*e^2) ≠ 0 ∧
    slopeXAt s k (4*e^2) ≠ 0 ∧ slopeXAt s k (6*e^2) ≠ 0 ∧
    slopeXAt s k (8*e^2) ≠ 0 ∧ slopeXAt s k (12*e^2) ≠ 0 := by
  repeat' constructor
  all_goals exact ne_of_gt (slopeX_pos hs hk (by positivity))

theorem merJacobian12_apply {s : ℝ} (hs : 0 < s) {k : ℕ} (hk : 0 < k) {e : ℝ} (he : e ≠ 0) (v : E) :
    merJacobian12At s k e v =
    ![slopeXAt s k (2*e^2)*(2*e*v 0+e*v 1) + 2*e^2*slopeSAt s k (2*e^2)*v 5,
      slopeXAt s k (3*e^2)*(3*e*v 0+e*v 2-3*e^2*v 4) + 3*e^2*slopeSAt s k (3*e^2)*v 5,
      slopeXAt s k (4*e^2)*(4*e*v 0+e*v 3-4*e^2*v 4) + 4*e^2*slopeSAt s k (4*e^2)*v 5,
      slopeXAt s k (6*e^2)*(3*e*v 1+2*e*v 2-6*e^2*v 4) + 6*e^2*slopeSAt s k (6*e^2)*v 5,
      slopeXAt s k (8*e^2)*(4*e*v 1+2*e*v 3-8*e^2*v 4) + 8*e^2*slopeSAt s k (8*e^2)*v 5,
      slopeXAt s k (12*e^2)*(4*e*v 2+3*e*v 3) + 12*e^2*slopeSAt s k (12*e^2)*v 5] := by
  obtain ⟨h2,h3,h4,h6,h8,h12⟩ := slope_denominators hs hk e
  ext i
  fin_cases i <;>
    simp [merJacobian12At, observationScale_apply, normal12_apply, relativeScale_apply,
      populationVectorAt, populationRatioAt, starProducts] <;>
    field_simp [he,h2,h3,h4,h6,h8,h12] <;> ring

theorem merJacobian14_apply {s : ℝ} (hs : 0 < s) {k : ℕ} (hk : 0 < k) {e : ℝ} (he : e ≠ 0) (v : E) :
    merJacobian14At s k e v =
    ![slopeXAt s k (2*e^2)*(2*e*v 0+e*v 1-2*e^2*v 4) + 2*e^2*slopeSAt s k (2*e^2)*v 5,
      slopeXAt s k (3*e^2)*(3*e*v 0+e*v 2-3*e^2*v 4) + 3*e^2*slopeSAt s k (3*e^2)*v 5,
      slopeXAt s k (4*e^2)*(4*e*v 0+e*v 3) + 4*e^2*slopeSAt s k (4*e^2)*v 5,
      slopeXAt s k (6*e^2)*(3*e*v 1+2*e*v 2) + 6*e^2*slopeSAt s k (6*e^2)*v 5,
      slopeXAt s k (8*e^2)*(4*e*v 1+2*e*v 3-8*e^2*v 4) + 8*e^2*slopeSAt s k (8*e^2)*v 5,
      slopeXAt s k (12*e^2)*(4*e*v 2+3*e*v 3-12*e^2*v 4) + 12*e^2*slopeSAt s k (12*e^2)*v 5] := by
  obtain ⟨h2,h3,h4,h6,h8,h12⟩ := slope_denominators hs hk e
  ext i
  fin_cases i <;>
    simp [merJacobian14At, observationScale_apply, normal14_apply, relativeScale_apply,
      populationVectorAt, populationRatioAt, starProducts] <;>
    field_simp [he,h2,h3,h4,h6,h8,h12] <;> ring

theorem merChart12_hasStrictFDerivAt {s : ℝ} (hs : 0 < s) {k : ℕ} (hk : 0 < k) {e : ℝ} (he : 0 < e) :
    HasStrictFDerivAt (merChart12 k) (merJacobian12At s k e).toContinuousLinearMap (starPoint s e) := by
  apply hasStrictFDerivAt_pi'.2
  intro i
  fin_cases i
  · have H := merSignal_hasStrictFDerivAt (edgeAt_hasStrictFDerivAt s e false 0 1) (by simpa [starPoint] using hs) k
    convert H using 1 <;> ext v <;>
      simp [merChart12, path12, edgeAt, merJacobian12_apply hs hk he.ne',
        edgeDerivAt, coord, starPoint, pow_two, mul_assoc, mul_left_comm, mul_comm]
    ring_nf
  · have H := merSignal_hasStrictFDerivAt (edgeAt_hasStrictFDerivAt s e true 0 2) (by simpa [starPoint] using hs) k
    convert H using 1 <;> ext v <;>
      simp [merChart12, path12, edgeAt, merJacobian12_apply hs hk he.ne',
        edgeDerivAt, coord, starPoint, pow_two, mul_assoc, mul_left_comm, mul_comm]
    ring_nf
    simp
  · have H := merSignal_hasStrictFDerivAt (edgeAt_hasStrictFDerivAt s e true 0 3) (by simpa [starPoint] using hs) k
    convert H using 1 <;> ext v <;>
      simp [merChart12, path12, edgeAt, merJacobian12_apply hs hk he.ne',
        edgeDerivAt, coord, starPoint, pow_two, mul_assoc, mul_left_comm, mul_comm]
    ring_nf
    simp
  · have H := merSignal_hasStrictFDerivAt (edgeAt_hasStrictFDerivAt s e true 1 2) (by simpa [starPoint] using hs) k
    convert H using 1 <;> ext v <;>
      simp [merChart12, path12, edgeAt, merJacobian12_apply hs hk he.ne',
        edgeDerivAt, coord, starPoint, pow_two, mul_assoc, mul_left_comm, mul_comm]
    ring_nf
  · have H := merSignal_hasStrictFDerivAt (edgeAt_hasStrictFDerivAt s e true 1 3) (by simpa [starPoint] using hs) k
    convert H using 1 <;> ext v <;>
      simp [merChart12, path12, edgeAt, merJacobian12_apply hs hk he.ne',
        edgeDerivAt, coord, starPoint, pow_two, mul_assoc, mul_left_comm, mul_comm]
    ring_nf
  · have H := merSignal_hasStrictFDerivAt (edgeAt_hasStrictFDerivAt s e false 2 3) (by simpa [starPoint] using hs) k
    convert H using 1 <;> ext v <;>
      simp [merChart12, path12, edgeAt, merJacobian12_apply hs hk he.ne',
        edgeDerivAt, coord, starPoint, pow_two, mul_assoc, mul_left_comm, mul_comm]
    ring_nf

theorem merChart14_hasStrictFDerivAt {s : ℝ} (hs : 0 < s) {k : ℕ} (hk : 0 < k) {e : ℝ} (he : 0 < e) :
    HasStrictFDerivAt (merChart14 k) (merJacobian14At s k e).toContinuousLinearMap (starPoint s e) := by
  apply hasStrictFDerivAt_pi'.2
  intro i
  fin_cases i
  · have H := merSignal_hasStrictFDerivAt (edgeAt_hasStrictFDerivAt s e true 0 1) (by simpa [starPoint] using hs) k
    convert H using 1 <;> ext v <;>
      simp [merChart14, path14, edgeAt, merJacobian14_apply hs hk he.ne',
        edgeDerivAt, coord, starPoint, pow_two, mul_assoc, mul_left_comm, mul_comm]
    ring_nf
    simp
  · have H := merSignal_hasStrictFDerivAt (edgeAt_hasStrictFDerivAt s e true 0 2) (by simpa [starPoint] using hs) k
    convert H using 1 <;> ext v <;>
      simp [merChart14, path14, edgeAt, merJacobian14_apply hs hk he.ne',
        edgeDerivAt, coord, starPoint, pow_two, mul_assoc, mul_left_comm, mul_comm]
    ring_nf
    simp
  · have H := merSignal_hasStrictFDerivAt (edgeAt_hasStrictFDerivAt s e false 0 3) (by simpa [starPoint] using hs) k
    convert H using 1 <;> ext v <;>
      simp [merChart14, path14, edgeAt, merJacobian14_apply hs hk he.ne',
        edgeDerivAt, coord, starPoint, pow_two, mul_assoc, mul_left_comm, mul_comm]
    ring_nf
  · have H := merSignal_hasStrictFDerivAt (edgeAt_hasStrictFDerivAt s e false 1 2) (by simpa [starPoint] using hs) k
    convert H using 1 <;> ext v <;>
      simp [merChart14, path14, edgeAt, merJacobian14_apply hs hk he.ne',
        edgeDerivAt, coord, starPoint, pow_two, mul_assoc, mul_left_comm, mul_comm]
    ring_nf
  · have H := merSignal_hasStrictFDerivAt (edgeAt_hasStrictFDerivAt s e true 1 3) (by simpa [starPoint] using hs) k
    convert H using 1 <;> ext v <;>
      simp [merChart14, path14, edgeAt, merJacobian14_apply hs hk he.ne',
        edgeDerivAt, coord, starPoint, pow_two, mul_assoc, mul_left_comm, mul_comm]
    ring_nf
  · have H := merSignal_hasStrictFDerivAt (edgeAt_hasStrictFDerivAt s e true 2 3) (by simpa [starPoint] using hs) k
    convert H using 1 <;> ext v <;>
      simp [merChart14, path14, edgeAt, merJacobian14_apply hs hk he.ne',
        edgeDerivAt, coord, starPoint, pow_two, mul_assoc, mul_left_comm, mul_comm]
    ring_nf

end QuartetKmer
