import AkutsuPseudocount.Clone

open scoped BigOperators
noncomputable section

namespace AkutsuPseudocount

variable {J A R C : Type*}

/-- The generator definition agrees exactly with the usual normalized KL expression. -/
theorem relativeEntropy_eq_standard [Fintype A] (q p : A → ℝ)
    (hq : ∀ a, 0 < q a) (hs : ∑ a, p a = ∑ a, q a) :
    relativeEntropy q p = ∑ a, p a * Real.log (p a / q a) := by
  have hatom (a : A) : q a * klAtom (p a / q a) =
      p a * Real.log (p a / q a) - p a + q a := by
    unfold klAtom
    field_simp [(hq a).ne'] <;> ring
  simp only [relativeEntropy, hatom, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  linarith

theorem LocalInstance.profile_normalized [Fintype R] [Nonempty R]
    [Fintype A] [DecidableEq A] (I : LocalInstance R A) (x : I.Choice)
    (j : Fin I.width) : ∑ a, I.profile x j a = 1 := by
  have hn : (Fintype.card R : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  simp only [LocalInstance.profile, average, Pi.smul_apply, smul_eq_mul, Finset.sum_apply]
  rw [← Finset.mul_sum, Finset.sum_comm]
  simp [LocalInstance.rowProfile, hn]

theorem relativeEntropy_nonnegative [Fintype A] (q p : A → ℝ)
    (hq : ∀ a, 0 < q a) (hp : ∀ a, 0 ≤ p a) : 0 ≤ relativeEntropy q p := by
  exact Finset.sum_nonneg (fun a _ => mul_nonneg (hq a).le
    (klAtom_nonneg (div_nonneg (hp a) (hq a).le)))

theorem information_nonnegative [Fintype J] [Fintype A] (q : A → ℝ)
    (hq : ∀ a, 0 < q a) (p : Profile J A) (hp : NonnegativeProfile p) :
    0 ≤ information q p := by
  exact mul_nonneg (by positivity) (Finset.sum_nonneg
    (fun j _ => relativeEntropy_nonnegative q (p j) hq (hp j)))

/-- Dimension-free multiplicative retention of the full average information score. -/
theorem information_smoothing_bounds [Fintype J] [Fintype A]
    (q : A → ℝ) (hq : ∀ a, 0 < q a) (p : Profile J A)
    (hp : NonnegativeProfile p) (eps : ℝ) (he0 : 0 ≤ eps) (he1 : eps ≤ 1) :
    dilutionCoeff eps * information q p ≤ smoothedInformation eps q p ∧
      smoothedInformation eps q p ≤ (1 - eps) * information q p := by
  have h j := relativeEntropy_smoothing_bounds q (p j) hq (hp j) eps he0 he1
  constructor
  · have hs := Finset.sum_le_sum (fun j (_ : j ∈ (Finset.univ : Finset J)) => (h j).1)
    have hm := mul_le_mul_of_nonneg_left hs
      (show 0 ≤ (Fintype.card J : ℝ)⁻¹ by positivity)
    simpa only [information, smoothedInformation, smoothProfile, ← Finset.mul_sum,
      mul_left_comm, mul_assoc] using hm
  · have hs := Finset.sum_le_sum (fun j (_ : j ∈ (Finset.univ : Finset J)) => (h j).2)
    have hm := mul_le_mul_of_nonneg_left hs
      (show 0 ≤ (Fintype.card J : ℝ)⁻¹ by positivity)
    simpa only [information, smoothedInformation, smoothProfile, ← Finset.mul_sum,
      mul_left_comm, mul_assoc] using hm

theorem smoothedInformation_le_information [Fintype J] [Fintype A]
    (q : A → ℝ) (hq : ∀ a, 0 < q a) (p : Profile J A)
    (hp : NonnegativeProfile p) (eps : ℝ) (he0 : 0 ≤ eps) (he1 : eps ≤ 1) :
    smoothedInformation eps q p ≤ information q p := by
  have h := (information_smoothing_bounds q hq p hp eps he0 he1).2
  have hn := information_nonnegative q hq p hp
  nlinarith

/-- Exact approximation transfer.  Copies may have chosen different starts. -/
theorem LocalInstance.transfer_approximation [Fintype R] [Fintype C] [Nonempty C]
    [Fintype A] [DecidableEq A] (I : LocalInstance R A)
    (q : A → ℝ) (hq : ∀ a, 0 < q a) (eps eta : ℝ)
    (he0 : 0 ≤ eps) (he1 : eps ≤ 1) (heta : eta ≤ 1)
    (x : (I.replicate C).Choice)
    (happrox : ∀ z : (I.replicate C).Choice,
      (1 - eta) * smoothedInformation eps q ((I.replicate C).profile z) ≤
        smoothedInformation eps q ((I.replicate C).profile x)) :
    ∃ y : I.Choice, ∀ z : I.Choice,
      (1 - eta) * dilutionCoeff eps * information q (I.profile z) ≤
        (1 - eps) * information q (I.profile y) := by
  obtain ⟨y, hy⟩ := I.round_copies q hq he0 he1 x
  refine ⟨y, fun z => ?_⟩
  have hz := (information_smoothing_bounds q hq (I.profile z)
    (I.profile_nonnegative z) eps he0 he1).1
  have hyl := (information_smoothing_bounds q hq (I.profile y)
    (I.profile_nonnegative y) eps he0 he1).2
  calc
    (1 - eta) * dilutionCoeff eps * information q (I.profile z) =
        (1 - eta) * (dilutionCoeff eps * information q (I.profile z)) := by ring
    _ ≤ (1 - eta) * smoothedInformation eps q (I.profile z) :=
      mul_le_mul_of_nonneg_left hz (sub_nonneg.mpr heta)
    _ = (1 - eta) * smoothedInformation eps q
        ((I.replicate C).profile (I.liftChoice z)) :=
      congrArg (fun p => (1 - eta) * smoothedInformation eps q p)
        (I.lift_profile (C := C) z).symm
    _ ≤ smoothedInformation eps q ((I.replicate C).profile x) := happrox (I.liftChoice z)
    _ ≤ smoothedInformation eps q (I.profile y) := hy
    _ ≤ (1 - eps) * information q (I.profile y) := hyl

/-- A concrete tolerance sufficient for a PTAS reduction. -/
theorem dilutionCoeff_tolerance {eps delta : ℝ} (he : 0 ≤ eps)
    (hd : 0 ≤ delta) (hsmall : eps ≤ delta ^ 2 / 16) :
    1 - delta / 2 ≤ dilutionCoeff eps := by
  have hs : Real.sqrt eps ≤ delta / 4 := by
    apply (Real.sqrt_le_iff).2
    constructor
    · positivity
    · nlinarith
  have hc := dilutionCoeff_sqrt_lower he
  linarith

/-- The exact transfer implies a `(1-delta)` guarantee after sufficiently dilute replication. -/
theorem LocalInstance.transfer_tolerance [Fintype R] [Fintype C] [Nonempty C]
    [Fintype A] [DecidableEq A] (I : LocalInstance R A)
    (q : A → ℝ) (hq : ∀ a, 0 < q a) (eps delta : ℝ)
    (he : 0 ≤ eps) (hd0 : 0 ≤ delta) (hd1 : delta ≤ 1)
    (hsmall : eps ≤ delta ^ 2 / 16) (x : (I.replicate C).Choice)
    (happrox : ∀ z : (I.replicate C).Choice,
      (1 - delta / 2) * smoothedInformation eps q ((I.replicate C).profile z) ≤
        smoothedInformation eps q ((I.replicate C).profile x)) :
    ∃ y : I.Choice, ∀ z : I.Choice,
      (1 - delta) * information q (I.profile z) ≤ information q (I.profile y) := by
  have hdsq : delta ^ 2 ≤ 1 := by
    nlinarith [mul_self_le_mul_self hd0 hd1]
  have he1 : eps ≤ 1 := by nlinarith
  obtain ⟨y, hy⟩ := I.transfer_approximation q hq eps (delta / 2)
    he he1 (by linarith) x happrox
  refine ⟨y, fun z => ?_⟩
  have hc := dilutionCoeff_tolerance he hd0 hsmall
  have hz := information_nonnegative q hq (I.profile z) (I.profile_nonnegative z)
  have hyr := information_nonnegative q hq (I.profile y) (I.profile_nonnegative y)
  have hprod : 1 - delta ≤ (1 - delta / 2) * dilutionCoeff eps := by
    have h := mul_le_mul_of_nonneg_left hc (show 0 ≤ 1 - delta / 2 by linarith)
    nlinarith [sq_nonneg delta]
  have hleft := mul_le_mul_of_nonneg_right hprod hz
  have hright : (1 - eps) * information q (I.profile y) ≤ information q (I.profile y) := by
    nlinarith
  exact hleft.trans ((hy z).trans hright)

/-- The effective pseudocount fraction is a convex-mixture parameter. -/
theorem dilution_mem_unit {alpha : ℝ} (ha : 0 ≤ alpha) {N : ℕ} (hN : 0 < N) :
    0 ≤ dilution alpha N ∧ dilution alpha N < 1 := by
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  have hden : 0 < (N : ℝ) + alpha := by linarith
  constructor
  · exact div_nonneg ha hden.le
  · unfold dilution
    apply (div_lt_one hden).2
    linarith

/-- Integer replication may be chosen using this rational mass threshold. -/
theorem dilution_mass_threshold {alpha delta : ℝ} (ha : 0 ≤ alpha)
    {N : ℕ} (hN : 0 < N) (hlarge : 16 * alpha ≤ delta ^ 2 * N) :
    dilution alpha N ≤ delta ^ 2 / 16 := by
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  have hden : 0 < (N : ℝ) + alpha := by linarith
  unfold dilution
  apply (div_le_iff₀ hden).2
  have hn := mul_nonneg (sq_nonneg delta) ha
  nlinarith

/-- A fixed number of copies, depending only on tolerance and prior mass, suffices. -/
theorem replication_mass_threshold {alpha delta : ℝ} {n r : ℕ}
    (hn : 1 ≤ n) (hlarge : 16 * alpha ≤ delta ^ 2 * r) :
    16 * alpha ≤ delta ^ 2 * (n * r : ℕ) := by
  have hnr : (r : ℝ) ≤ (n * r : ℕ) := by
    exact_mod_cast (show r ≤ n * r by nlinarith)
  exact hlarge.trans (mul_le_mul_of_nonneg_left hnr (sq_nonneg delta))

/-- A square-root-sized total mass has an explicit polynomial dilution threshold. -/
theorem square_root_mass_threshold {alpha delta K : ℝ} {N : ℕ}
    (ha : 0 ≤ alpha) (hquad : alpha ^ 2 ≤ K ^ 2 * N)
    (hlarge : 256 * K ^ 2 ≤ delta ^ 4 * N) :
    16 * alpha ≤ delta ^ 2 * N := by
  have hN : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have hq := mul_le_mul_of_nonneg_left hquad (show (0 : ℝ) ≤ 256 by norm_num)
  have hl := mul_le_mul_of_nonneg_right hlarge hN
  have hr : 0 ≤ delta ^ 2 * N := mul_nonneg (sq_nonneg delta) hN
  by_contra hbad
  have hlt : delta ^ 2 * N < 16 * alpha := lt_of_not_ge hbad
  have hp : 0 < (16 * alpha - delta ^ 2 * N) *
      (16 * alpha + delta ^ 2 * N) :=
    mul_pos (sub_pos.mpr hlt) (by linarith)
  nlinarith

/-- Rewriting count pseudocounts as background dilution is exact. -/
theorem count_smoothing_identity (count q alpha : ℝ) (N : ℕ)
    (hN : (N : ℝ) ≠ 0) (hden : (N : ℝ) + alpha ≠ 0) :
    (count + alpha * q) / ((N : ℝ) + alpha) =
      (1 - dilution alpha N) * (count / N) + dilution alpha N * q := by
  unfold dilution
  field_simp [hN, hden] <;> ring

end AkutsuPseudocount
end
