import QuartetKmer.AllKExpansion

/-! Finite quotient geometry. Opposite-pair differences annihilate all four
pendant columns. Only a two-by-two linear system controls invertibility and
the resolving-edge coordinate of the competing local inverse. -/

noncomputable section
namespace QuartetKmer

theorem normal12_apply (w v : E) : normal12 w v =
    ![v 0+v 1+w 0*v 5, v 0+v 2-v 4+w 1*v 5, v 0+v 3-v 4+w 2*v 5,
      v 1+v 2-v 4+w 3*v 5, v 1+v 3-v 4+w 4*v 5, v 2+v 3+w 5*v 5] := by
  change Matrix.mulVec (normalMatrix12 w) v = _
  ext i
  fin_cases i <;>
    simp [normalMatrix12, Matrix.mulVec,
      dotProduct, Fin.sum_univ_succ] <;> ring

theorem normal14_apply (w v : E) : normal14 w v =
    ![v 0+v 1-v 4+w 0*v 5, v 0+v 2-v 4+w 1*v 5, v 0+v 3+w 2*v 5,
      v 1+v 2+w 3*v 5, v 1+v 3-v 4+w 4*v 5, v 2+v 3-v 4+w 5*v 5] := by
  change Matrix.mulVec (normalMatrix14 w) v = _
  ext i
  fin_cases i <;>
    simp [normalMatrix14, Matrix.mulVec,
      dotProduct, Fin.sum_univ_succ] <;> ring

theorem quotient12 (w v : E) :
    quotientA (normal12 w v) = 2*v 4 + quotientA w*v 5 ∧
    quotientB (normal12 w v) = 2*v 4 + quotientB w*v 5 := by
  rw [normal12_apply]
  constructor <;> simp [quotientA, quotientB] <;> ring

theorem quotient14 (w v : E) :
    quotientA (normal14 w v) = quotientA w*v 5 ∧
    quotientB (normal14 w v) = -2*v 4 + quotientB w*v 5 := by
  rw [normal14_apply]
  constructor <;> simp [quotientA, quotientB] <;> ring

private theorem pendant_kernel (v : E) (hs : v 5 = 0) (hh : v 4 = 0)
    (h0 : v 0+v 1 = 0) (h1 : v 0+v 2 = 0)
    (h2 : v 0+v 3 = 0) (h3 : v 1+v 2 = 0) : v = 0 := by
  ext i
  fin_cases i
  · change v 0 = 0; linarith
  · change v 1 = 0; linarith
  · change v 2 = 0; linarith
  · change v 3 = 0; linarith
  · exact hh
  · exact hs

theorem normal12_injective (w : E) (hd : quotientB w - quotientA w ≠ 0) :
    Function.Injective (normal12 w) := by
  apply LinearMap.ker_eq_bot.mp
  apply LinearMap.ker_eq_bot'.mpr
  intro v hv
  have ha := (quotient12 w v).1
  have hb := (quotient12 w v).2
  rw [hv] at ha hb
  simp only [quotientA, quotientB, Pi.zero_apply, add_zero, sub_zero] at ha hb
  have hsprod : (quotientB w - quotientA w)*v 5 = 0 := by
    dsimp [quotientA, quotientB]
    linear_combination ha - hb
  have hs : v 5 = 0 := (mul_eq_zero.mp hsprod).resolve_left hd
  have hh : v 4 = 0 := by simp [hs] at ha; linarith
  have h0 := congrFun hv 0
  have h1 := congrFun hv 1
  have h2 := congrFun hv 2
  have h3 := congrFun hv 3
  simp [normal12_apply, hs, hh] at h0 h1 h2 h3
  exact pendant_kernel v hs hh h0 h1 h2 h3

theorem normal14_injective (w : E) (ha0 : quotientA w ≠ 0) :
    Function.Injective (normal14 w) := by
  apply LinearMap.ker_eq_bot.mp
  apply LinearMap.ker_eq_bot'.mpr
  intro v hv
  have ha := (quotient14 w v).1
  have hb := (quotient14 w v).2
  rw [hv] at ha hb
  have hsprod : quotientA w*v 5 = 0 := by simpa [quotientA] using ha.symm
  have hs : v 5 = 0 := (mul_eq_zero.mp hsprod).resolve_left ha0
  have hh : v 4 = 0 := by simp [quotientB, hs] at hb; linarith
  have h0 := congrFun hv 0
  have h1 := congrFun hv 1
  have h2 := congrFun hv 2
  have h3 := congrFun hv 3
  simp [normal14_apply, hs, hh] at h0 h1 h2 h3
  exact pendant_kernel v hs hh h0 h1 h2 h3

def normalEquiv12 (w : E) (hd : quotientB w - quotientA w ≠ 0) : E ≃L[ℝ] E :=
  (LinearEquiv.ofInjectiveEndo (normal12 w) (normal12_injective w hd)).toContinuousLinearEquiv

def normalEquiv14 (w : E) (ha : quotientA w ≠ 0) : E ≃L[ℝ] E :=
  (LinearEquiv.ofInjectiveEndo (normal14 w) (normal14_injective w ha)).toContinuousLinearEquiv

@[simp] theorem normalEquiv12_apply (w : E) (hd) (v : E) :
    normalEquiv12 w hd v = normal12 w v := rfl

@[simp] theorem normalEquiv14_apply (w : E) (ha) (v : E) :
    normalEquiv14 w ha v = normal14 w v := rfl

theorem normal12_inward (w : E) : normal12 w inward12 = normalInward := by
  ext i
  fin_cases i <;> simp [normal12_apply, inward12, normalInward]

/-- The quotient alone determines the inverse resolving-edge coordinate. -/
theorem normal14_inward_coordinate (w : E) (ha : quotientA w ≠ 0)
    (z : E) (hz : normal14 w z = normalInward) :
    z 4 = (quotientB w - quotientA w) / quotientA w := by
  have hA := (quotient14 w z).1
  have hB := (quotient14 w z).2
  rw [hz] at hA hB
  have hA' : quotientA w*z 5 = 2 := by
    rw [← hA]
    norm_num [quotientA, normalInward]
  have hB' : -2*z 4 + quotientB w*z 5 = 2 := by
    rw [← hB]
    norm_num [quotientB, normalInward]
  have hh : quotientA w*z 4 = quotientB w - quotientA w := by
    linear_combination (quotientB w / 2)*hA' - (quotientA w / 2)*hB'
  apply (eq_div_iff ha).mpr
  simpa [mul_comm] using hh

/-- Exact inverse resolving-edge coordinate, uniform in the population tangent. -/
theorem normal14_inverse_inward (w : E) (ha : quotientA w ≠ 0) :
    ((normalEquiv14 w ha).symm normalInward) 4 =
      (quotientB w - quotientA w) / quotientA w :=
  normal14_inward_coordinate w ha _
    ((normalEquiv14 w ha).apply_symm_apply normalInward)

theorem star_products_pos {e : ℝ} (he : 0 < e) (i : Fin 6) :
    0 < starProducts e i := by
  fin_cases i <;> simp [starProducts] <;> positivity

theorem relativeScale_apply (e : ℝ) (v : E) : relativeScale e v =
    ![e⁻¹*v 0, (2*e)⁻¹*v 1, (3*e)⁻¹*v 2, (4*e)⁻¹*v 3, v 4, v 5] := by
  ext i
  fin_cases i <;> simp [relativeScale, Matrix.toLin'_apply, Matrix.mulVec_diagonal]

theorem observationScale_apply (k : ℕ) (e : ℝ) (v : E) (i : Fin 6) :
    observationScale k e v i = starProducts e i * slopeX k (starProducts e i) * v i := by
  simp [observationScale, Matrix.toLin'_apply, Matrix.mulVec_diagonal]

theorem relativeScale_injective {e : ℝ} (he : e ≠ 0) :
    Function.Injective (relativeScale e) := by
  intro u v huv
  ext i
  have hc := congrFun huv i
  have hcoef : (![e⁻¹, (2*e)⁻¹, (3*e)⁻¹, (4*e)⁻¹, 1, 1] : E) i ≠ 0 := by
    fin_cases i <;> simp [he]
  apply mul_left_cancel₀ hcoef
  simpa [relativeScale, Matrix.toLin'_apply, Matrix.mulVec_diagonal] using hc

theorem observationScale_injective {k : ℕ} (hk : 0 < k) {e : ℝ} (he : 0 < e) :
    Function.Injective (observationScale k e) := by
  intro u v huv
  ext i
  have hc := congrFun huv i
  have hrow : starProducts e i * slopeX k (starProducts e i) ≠ 0 :=
    ne_of_gt (mul_pos (star_products_pos he i)
      (slopeX_pos hk (le_of_lt (star_products_pos he i))))
  apply mul_left_cancel₀ hrow
  simpa only [observationScale_apply] using hc

theorem merJacobian12_injective {k : ℕ} (hk : 0 < k) {e : ℝ} (he : 0 < e)
    (hd : quotientB (populationVector k e) - quotientA (populationVector k e) ≠ 0) :
    Function.Injective (merJacobian12 k e) :=
  (observationScale_injective hk he).comp
    ((normal12_injective _ hd).comp (relativeScale_injective he.ne'))

theorem merJacobian14_injective {k : ℕ} (hk : 0 < k) {e : ℝ} (he : 0 < e)
    (ha : quotientA (populationVector k e) ≠ 0) :
    Function.Injective (merJacobian14 k e) :=
  (observationScale_injective hk he).comp
    ((normal14_injective _ ha).comp (relativeScale_injective he.ne'))

def merEquiv12 {k : ℕ} (hk : 0 < k) {e : ℝ} (he : 0 < e)
    (hd : quotientB (populationVector k e) - quotientA (populationVector k e) ≠ 0) :
    E ≃L[ℝ] E :=
  (LinearEquiv.ofInjectiveEndo (merJacobian12 k e)
    (merJacobian12_injective hk he hd)).toContinuousLinearEquiv

def merEquiv14 {k : ℕ} (hk : 0 < k) {e : ℝ} (he : 0 < e)
    (ha : quotientA (populationVector k e) ≠ 0) : E ≃L[ℝ] E :=
  (LinearEquiv.ofInjectiveEndo (merJacobian14 k e)
    (merJacobian14_injective hk he ha)).toContinuousLinearEquiv

@[simp] theorem merEquiv12_apply {k : ℕ} (hk : 0 < k) {e : ℝ} (he : 0 < e)
    (hd) (v : E) : merEquiv12 hk he hd v = merJacobian12 k e v := rfl

@[simp] theorem merEquiv14_apply {k : ℕ} (hk : 0 < k) {e : ℝ} (he : 0 < e)
    (ha) (v : E) : merEquiv14 hk he ha v = merJacobian14 k e v := rfl

theorem mer_inverse12_inward {k : ℕ} (hk : 0 < k) {e : ℝ} (he : 0 < e)
    (hd) :
    ((merEquiv12 hk he hd).symm (observationScale k e normalInward)) 4 = 1 := by
  have hrel : relativeScale e inward12 = inward12 := by
    ext i
    fin_cases i <;> simp [relativeScale_apply, inward12]
  have hv : merEquiv12 hk he hd inward12 = observationScale k e normalInward := by
    simp [merJacobian12, hrel, normal12_inward]
  rw [← hv, ContinuousLinearEquiv.symm_apply_apply]
  norm_num [inward12]

theorem mer_inverse14_inward {k : ℕ} (hk : 0 < k) {e : ℝ} (he : 0 < e)
    (ha) :
    ((merEquiv14 hk he ha).symm (observationScale k e normalInward)) 4 =
      (quotientB (populationVector k e) - quotientA (populationVector k e)) /
        quotientA (populationVector k e) := by
  let z := (merEquiv14 hk he ha).symm (observationScale k e normalInward)
  have hz : merJacobian14 k e z = observationScale k e normalInward :=
    (merEquiv14 hk he ha).apply_symm_apply _
  have hn : normal14 (populationVector k e) (relativeScale e z) = normalInward :=
    observationScale_injective hk he hz
  have hrel : relativeScale e z =
      (normalEquiv14 (populationVector k e) ha).symm normalInward := by
    apply (normalEquiv14 (populationVector k e) ha).injective
    simpa using hn
  have hcoord := congrFun hrel 4
  simpa [relativeScale_apply, z, normal14_inverse_inward] using hcoord

end QuartetKmer
