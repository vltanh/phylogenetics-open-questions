import AkutsuPseudocount

open scoped BigOperators
open AkutsuPseudocount

namespace AkutsuPseudocountChallenge

variable {J A R C : Type*}

/-- Paper Theorem 1; reviewed proof draft, uncompiled. -/
theorem scalar_lower (eps u : ℝ) (he0 : 0 ≤ eps) (he1 : eps ≤ 1)
    (hu : 0 ≤ u) :
    dilutionCoeff eps * klAtom u ≤ klAtom (eps + (1 - eps) * u) := by
  exact AkutsuPseudocount.scalar_smoothing_lower eps u he0 he1 hu

/-- Paper Theorem 1; reviewed proof draft, uncompiled. -/
theorem scalar_upper (eps u : ℝ) (he0 : 0 ≤ eps) (he1 : eps ≤ 1)
    (hu : 0 ≤ u) :
    klAtom (eps + (1 - eps) * u) ≤ (1 - eps) * klAtom u := by
  exact AkutsuPseudocount.scalar_smoothing_upper eps u he0 he1 hu

/-- Paper Theorem 1; reviewed proof draft, uncompiled. -/
theorem scalar_optimal (eps d : ℝ)
    (h : ∀ u : ℝ, 0 ≤ u → d * klAtom u ≤ klAtom (eps + (1 - eps) * u)) :
    d ≤ dilutionCoeff eps := by
  exact AkutsuPseudocount.scalar_coefficient_optimal eps d h

/-- Paper Theorem 1; reviewed proof draft, uncompiled. -/
theorem coefficient_nonnegative {eps : ℝ} (he : 0 ≤ eps) :
    0 ≤ dilutionCoeff eps := by
  exact AkutsuPseudocount.dilutionCoeff_nonneg he

/-- Paper Theorem 1; reviewed proof draft, uncompiled. -/
theorem coefficient_sqrt_bound {eps : ℝ} (he : 0 ≤ eps) :
    1 - 2 * Real.sqrt eps ≤ dilutionCoeff eps := by
  exact AkutsuPseudocount.dilutionCoeff_sqrt_lower he

/-- Paper Theorem 2; reviewed proof draft, uncompiled. -/
theorem kl_sandwich {A : Type*} [Fintype A]
    (q p : A → ℝ) (hq : ∀ a, 0 < q a) (hp : ∀ a, 0 ≤ p a)
    (eps : ℝ) (he0 : 0 ≤ eps) (he1 : eps ≤ 1) :
    dilutionCoeff eps * relativeEntropy q p ≤ relativeEntropy q (smooth eps q p) ∧
      relativeEntropy q (smooth eps q p) ≤ (1 - eps) * relativeEntropy q p := by
  exact AkutsuPseudocount.relativeEntropy_smoothing_bounds q p hq hp eps he0 he1

/-- Paper Theorem 2; reviewed proof draft, uncompiled. -/
theorem kl_normalization [Fintype A] (q p : A → ℝ)
    (hq : ∀ a, 0 < q a) (hs : ∑ a, p a = ∑ a, q a) :
    relativeEntropy q p = ∑ a, p a * Real.log (p a / q a) := by
  exact AkutsuPseudocount.relativeEntropy_eq_standard q p hq hs

/-- Paper Theorem 2; reviewed proof draft, uncompiled. -/
theorem empirical_normalization [Fintype R] [Nonempty R]
    [Fintype A] [DecidableEq A] (I : LocalInstance R A) (x : I.Choice)
    (j : Fin I.width) : ∑ a, I.profile x j a = 1 := by
  exact AkutsuPseudocount.LocalInstance.profile_normalized I x j

/-- Paper Theorem 2; reviewed proof draft, uncompiled. -/
theorem information_sandwich [Fintype J] [Fintype A]
    (q : A → ℝ) (hq : ∀ a, 0 < q a) (p : Profile J A)
    (hp : NonnegativeProfile p) (eps : ℝ) (he0 : 0 ≤ eps) (he1 : eps ≤ 1) :
    dilutionCoeff eps * information q p ≤ smoothedInformation eps q p ∧
      smoothedInformation eps q p ≤ (1 - eps) * information q p := by
  exact AkutsuPseudocount.information_smoothing_bounds q hq p hp eps he0 he1

/-- Paper Theorem 3; reviewed proof draft, uncompiled. -/
theorem information_convexity [Fintype J] [Fintype A] (q : A → ℝ)
    (hq : ∀ a, 0 < q a) :
    ConvexOn ℝ {p : Profile J A | NonnegativeProfile p} (information q) := by
  exact AkutsuPseudocount.information_convex q hq

/-- Paper Theorem 3; reviewed proof draft, uncompiled. -/
theorem smoothed_convexity [Fintype J] [Fintype A] (q : A → ℝ)
    (hq : ∀ a, 0 < q a) {eps : ℝ} (he0 : 0 ≤ eps) (he1 : eps ≤ 1) :
    ConvexOn ℝ {p : Profile J A | NonnegativeProfile p}
      (smoothedInformation eps q) := by
  exact AkutsuPseudocount.smoothedInformation_convex q hq he0 he1

/-- Paper Theorem 3; reviewed proof draft, uncompiled. -/
theorem round_one_group [Fintype C] [Nonempty C]
    (F : Profile J A → ℝ)
    (hF : ConvexOn ℝ {p : Profile J A | NonnegativeProfile p} F)
    (base : Profile J A) (hb : NonnegativeProfile base)
    (v : C → Profile J A) (hv : ∀ c, NonnegativeProfile (v c)) :
    ∃ c, F (base + average v) ≤ F (base + v c) := by
  exact AkutsuPseudocount.round_one_group F hF base hb v hv

/-- Paper Theorem 3; reviewed proof draft, uncompiled. -/
theorem round_all_groups [Fintype C] [Nonempty C]
    (F : Profile J A → ℝ)
    (hF : ConvexOn ℝ {p : Profile J A | NonnegativeProfile p} F)
    (s : Finset R) (base : Profile J A) (hb : NonnegativeProfile base)
    (v : R → C → Profile J A) (hv : ∀ i c, NonnegativeProfile (v i c)) :
    ∃ select : R → C,
      F (base + ∑ i ∈ s, average (v i)) ≤ F (base + ∑ i ∈ s, v i (select i)) := by
  exact AkutsuPseudocount.round_groups F hF s base hb v hv

/-- Paper Theorem 4; reviewed proof draft, uncompiled. -/
theorem lift_preserves_profile [Fintype R] [Fintype C] [Nonempty C]
    [DecidableEq A] (I : LocalInstance R A) (x : I.Choice) :
    (I.replicate C).profile (I.liftChoice x) = I.profile x := by
  exact AkutsuPseudocount.LocalInstance.lift_profile I x

/-- Paper Theorem 4; reviewed proof draft, uncompiled. -/
theorem collapse_independent_copies [Fintype R] [Fintype C] [Nonempty C]
    [Fintype A] [DecidableEq A] (I : LocalInstance R A)
    (q : A → ℝ) (hq : ∀ a, 0 < q a) {eps : ℝ}
    (he0 : 0 ≤ eps) (he1 : eps ≤ 1) (x : (I.replicate C).Choice) :
    ∃ y : I.Choice,
      smoothedInformation eps q ((I.replicate C).profile x) ≤
        smoothedInformation eps q (I.profile y) := by
  exact AkutsuPseudocount.LocalInstance.round_copies I q hq he0 he1 x

/-- Paper Theorem 5; reviewed proof draft, uncompiled. -/
theorem exact_approximation_transfer [Fintype R] [Fintype C] [Nonempty C]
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
  exact AkutsuPseudocount.LocalInstance.transfer_approximation I q hq eps eta he0 he1 heta x happrox

/-- Paper Theorem 6; reviewed proof draft, uncompiled. -/
theorem coefficient_tolerance {eps delta : ℝ} (he : 0 ≤ eps)
    (hd : 0 ≤ delta) (hsmall : eps ≤ delta ^ 2 / 16) :
    1 - delta / 2 ≤ dilutionCoeff eps := by
  exact AkutsuPseudocount.dilutionCoeff_tolerance he hd hsmall

/-- Paper Theorem 6; reviewed proof draft, uncompiled. -/
theorem approximation_tolerance [Fintype R] [Fintype C] [Nonempty C]
    [Fintype A] [DecidableEq A] (I : LocalInstance R A)
    (q : A → ℝ) (hq : ∀ a, 0 < q a) (eps delta : ℝ)
    (he : 0 ≤ eps) (hd0 : 0 ≤ delta) (hd1 : delta ≤ 1)
    (hsmall : eps ≤ delta ^ 2 / 16) (x : (I.replicate C).Choice)
    (happrox : ∀ z : (I.replicate C).Choice,
      (1 - delta / 2) * smoothedInformation eps q ((I.replicate C).profile z) ≤
        smoothedInformation eps q ((I.replicate C).profile x)) :
    ∃ y : I.Choice, ∀ z : I.Choice,
      (1 - delta) * information q (I.profile z) ≤ information q (I.profile y) := by
  exact AkutsuPseudocount.LocalInstance.transfer_tolerance I q hq eps delta he hd0 hd1 hsmall x happrox

/-- Paper Theorem 6; reviewed proof draft, uncompiled. -/
theorem mass_threshold {alpha delta : ℝ} (ha : 0 ≤ alpha)
    {N : ℕ} (hN : 0 < N) (hlarge : 16 * alpha ≤ delta ^ 2 * N) :
    dilution alpha N ≤ delta ^ 2 / 16 := by
  exact AkutsuPseudocount.dilution_mass_threshold ha hN hlarge

/-- Paper Theorem 6; reviewed proof draft, uncompiled. -/
theorem replication_threshold {alpha delta : ℝ} {n r : ℕ}
    (hn : 1 ≤ n) (hlarge : 16 * alpha ≤ delta ^ 2 * r) :
    16 * alpha ≤ delta ^ 2 * (n * r : ℕ) := by
  exact AkutsuPseudocount.replication_mass_threshold hn hlarge

/-- Paper Theorem 6; reviewed proof draft, uncompiled. -/
theorem pseudocount_identity (count q alpha : ℝ) (N : ℕ)
    (hN : (N : ℝ) ≠ 0) (hden : (N : ℝ) + alpha ≠ 0) :
    (count + alpha * q) / ((N : ℝ) + alpha) =
      (1 - dilution alpha N) * (count / N) + dilution alpha N * q := by
  exact AkutsuPseudocount.count_smoothing_identity count q alpha N hN hden

/-- Paper Theorem 7; reviewed proof draft, uncompiled. -/
theorem square_root_schedule {alpha delta K : ℝ} {N : ℕ}
    (ha : 0 ≤ alpha) (hquad : alpha ^ 2 ≤ K ^ 2 * N)
    (hlarge : 256 * K ^ 2 ≤ delta ^ 4 * N) :
    16 * alpha ≤ delta ^ 2 * N := by
  exact AkutsuPseudocount.square_root_mass_threshold ha hquad hlarge

end AkutsuPseudocountChallenge
