module

public import RateMoment.AllStatistics
public import RateMoment.InverseLevel

set_option autoImplicit false

@[expose] public section
noncomputable section

namespace RateMomentChallenge
open RateMoment
open Set MeasureTheory Filter Topology
open scoped Classical

theorem tripod_iff {ι κ : Type*} [Fintype ι] [Fintype κ]
    (w r : ι → ℝ) (v s : κ → ℝ) (u t : ℝ)
    (hw : ∑ i, w i = 1) (hv : ∑ i, v i = 1) :
    tripod w r u = tripod v s t ↔ sameNodes w r u v s t := by
  exact RateMoment.tripod_iff w r v s u t hw hv

theorem law_tripod_iff {μ ν : Measure ℝ} {d : ℕ}
    (hμ : admissible d μ) (hν : admissible d ν)
    {u t : ℝ} (hu : 2 < u) (ht : 2 < t) :
    lawTripod μ u = lawTripod ν t ↔ ∀ j, lawLaplace μ (nodes u j) = lawLaplace ν (nodes t j) := by
  exact RateMoment.law_tripod_iff hμ hν hu ht

theorem clock_comparison {ι κ : Type*} [Fintype ι] [Fintype κ]
    (w r : ι → ℝ) (v s : κ → ℝ) (u t : ℝ)
    (hw : supported w r) (hv : supported v s)
    (h : tripod w r u = tripod v s t) :
    (u < 4 ↔ t < 4) ∧ (u = 4 ↔ t = 4) ∧ (4 < u ↔ 4 < t) := by
  exact RateMoment.clock_comparison w r v s u t hw hv h

theorem law_clock_comparison {μ ν : Measure ℝ} {d : ℕ}
    (hμ : admissible d μ) (hν : admissible d ν)
    {u t : ℝ} (hu : 2 < u) (ht : 2 < t) (h : lawTripod μ u = lawTripod ν t) :
    (u < 4 ↔ t < 4) ∧ (u = 4 ↔ t = 4) ∧ (4 < u ↔ 4 < t) := by
  exact RateMoment.law_clock_comparison hμ hν hu ht h

theorem signed_moment {J : Type*} [Fintype J] [DecidableEq J]
    (δ : ℝ) (v : J → ℝ) (j : J) {d n : ℕ} (hn : n ≤ d) :
    moment (contrastWeight d δ v j) (gridRate δ) n = 0 := by
  exact RateMoment.signed_moment δ v j hn

theorem response_off {J : Type*} [Fintype J] [DecidableEq J]
    (d : ℕ) {δ : ℝ} (hδ : 0 < δ) (v : J → ℝ)
    {i j : J} (h : i ≠ j) :
    laplace (contrastWeight d δ v j) (gridRate δ) (v i) = 0 := by
  exact RateMoment.response_off d hδ v h

theorem response_nonzero {J : Type*} [Fintype J] [DecidableEq J]
    (d : ℕ) {δ : ℝ} (hδ : 0 < δ) (v : J → ℝ)
    (hv : ∀ i, 0 < v i) (hi : Function.Injective v) (j : J) :
    response d δ v j ≠ 0 := by
  exact RateMoment.response_nonzero d hδ v hv hi j

theorem transform_neighborhood {J : Type} [Fintype J] [DecidableEq J] (d : ℕ)
    {M : ℝ} (hM : 1 < M) (u : J → ℝ) (hu : ∀ j, 0 < u j) (hi : Function.Injective u) :
    ∃ μ : RateLaw (Axes (d+1) J → Bool), Positive μ ∧ secondMoment μ < M ∧
      (∀ b, 0 < μ.weight b) ∧ ∀ᶠ v in 𝓝 u,
        ∃ ν : RateLaw (Axes (d+1) J → Bool), Positive ν ∧ secondMoment ν < M ∧
          (∀ b, 0 < ν.weight b) ∧ μ.rate = ν.rate ∧
          sameMoments d μ.weight μ.rate ν.weight ν.rate ∧
          ∀ i, correlation μ (u i) = correlation ν (v i) := by
  exact RateMoment.transform_neighborhood d hM u hu hi

theorem tripod_neighborhood (d : ℕ) {M u : ℝ} (hM : 1 < M) (hu : 2 < u) (he : u ≠ 4) :
    ∃ μ : RateLaw (Axes (d+1) (Fin 4) → Bool), Positive μ ∧ secondMoment μ < M ∧
      (∀ b, 0 < μ.weight b) ∧ ∀ᶠ t in 𝓝 u, 2 < t ∧
        ∃ ν : RateLaw (Axes (d+1) (Fin 4) → Bool), Positive ν ∧ secondMoment ν < M ∧
          (∀ b, 0 < ν.weight b) ∧ μ.rate = ν.rate ∧
          sameMoments d μ.weight μ.rate ν.weight ν.rate ∧
          tripod μ.weight μ.rate u = tripod ν.weight ν.rate t := by
  exact RateMoment.tripod_neighborhood d hM hu he

theorem identified_iff (d : ℕ) (h : ℝ → ℝ) : identified d h ↔ represented d h := by
  exact RateMoment.identified_iff d h

theorem identified_capped_iff (d : ℕ) (hd : 1 ≤ d) {M : ℝ} (hM : 1 < M)
    (h : ℝ → ℝ) : identifiedCapped d M h ↔ represented d h := by
  exact RateMoment.identified_capped_iff d hd hM h

theorem identified_laws_iff (d : ℕ) (h : ℝ → ℝ) : identifiedLaws d h ↔ represented d h := by
  exact RateMoment.identified_laws_iff d h

theorem laplace_feature_iff (d : ℕ) {t : ℝ} (ht : 0 < t) :
    identified d (fun x => Real.exp (-t*x)) ↔ t = 4 := by
  exact RateMoment.laplace_feature_iff d ht

theorem correlation_lower {ι : Type*} [Fintype ι]
    (μ : RateLaw ι) (t : ℝ) :
    Real.exp (-t) ≤ correlation μ t := by
  exact RateMoment.correlation_lower μ t

theorem slope_lower {ι : Type*} [Fintype ι]
    (μ : RateLaw ι) {M t : ℝ} (hM : secondMoment μ ≤ M)
    (ht : 0 ≤ t) : Real.exp (-M * t) ≤ tiltedSlope μ t := by
  exact RateMoment.slope_lower μ hM ht

theorem correlation_upper {ι : Type*} [Fintype ι]
    (μ : RateLaw ι) {M t : ℝ}
    (hM : 1 ≤ M) (h2 : secondMoment μ ≤ M) (ht : 0 ≤ t) :
    correlation μ t ≤ upperEnvelope M t := by
  exact RateMoment.correlation_upper μ hM h2 ht

theorem correlation_upper_strict {ι : Type*} [Fintype ι]
    (μ : RateLaw ι) (hp : Positive μ) {M t : ℝ}
    (hM : 1 < M) (h2 : secondMoment μ ≤ M) (ht : 0 < t) :
    correlation μ t < upperEnvelope M t := by
  exact RateMoment.correlation_upper_strict μ hp hM h2 ht

theorem strict_lower {ι : Type*} [Fintype ι] (μ : RateLaw ι)
    (hμ : 1 < secondMoment μ) {t : ℝ} (ht : 0 < t) :
    Real.exp (-t) < correlation μ t := by
  exact RateMoment.strict_lower μ hμ ht

theorem clock_identified_iff (d : ℕ) {M u : ℝ} (hM : 1 ≤ M) (hu : 2 < u) :
    clockIdentified d M u ↔ M = 1 ∨ u = 4 := by
  exact RateMoment.clock_identified_iff d hM hu

theorem law_clock_iff (d : ℕ) {u : ℝ} (hu : 2 < u) :
    (∀ (μ ν : Measure ℝ) (t : ℝ), admissible d μ → admissible d ν →
      2 < t → (∀ k ≤ d, lawMoment μ k = lawMoment ν k) →
      lawTripod μ u = lawTripod ν t → u = t) ↔ u = 4 := by
  exact RateMoment.law_clock_iff d hu

theorem cap_one_dirac {μ : Measure ℝ} {d : ℕ} {fin : Bool}
    (hμ : μ ∈ lawClass d fin (some 1)) : μ = Measure.dirac 1 := by
  exact RateMoment.cap_one_dirac hμ

theorem point_mass_iff {μ : Measure ℝ} {d : ℕ} {u : ℝ}
    (hμ : admissible d μ) (hu : 0 < u) :
    lawLaplace μ (2*u) = lawLaplace μ u ^ 2 ↔
      ∃ a : ℝ, 0 < a ∧ μ = Measure.dirac a := by
  exact RateMoment.point_mass_iff hμ hu

theorem point_mass_recovery {μ ν : Measure ℝ} {d : ℕ} {u t : ℝ}
    {a : ℝ} (hμ : admissible d μ) (hν : admissible d ν)
    (hu : 2 < u) (ht : 2 < t) (ha : μ = Measure.dirac a)
    (h : lawTripod μ u = lawTripod ν t) : μ = ν ∧ u = t := by
  exact RateMoment.point_mass_recovery hμ hν hu ht ha h

theorem edge_identified_iff {Y : Type*}
    (d : ℕ) (fin : Bool) (cap : Option ℝ)
    (hc : ∀ M : ℝ, cap = some M → 1 ≤ M) (h : ℝ → Y) :
    edgeIdentified d (lawClass d fin cap) h ↔ cap = some 1 ∨ edgeClasses h := by
  exact RateMoment.edge_identified_iff d fin cap hc h

theorem separating_pair (d : ℕ) (cap : Option ℝ)
    (hc : ∀ M : ℝ, cap = some M → 1 < M) {u x : ℝ}
    (hu : 2 < u) (hx : 0 < x) (ho : x ∉ range (nodes u)) :
    ∃ ρ ∈ lawClass d true cap, ∃ η ∈ lawClass d true cap,
      (∀ k ≤ d, lawMoment ρ k = lawMoment η k) ∧
      (∀ j, lawLaplace ρ (nodes u j) = lawLaplace η (nodes u j)) ∧
      lawLaplace ρ x < lawLaplace η x := by
  exact RateMoment.separating_pair d cap hc hu hx ho

theorem bridge_pair (d : ℕ) (cap : Option ℝ)
    (hc : ∀ M : ℝ, cap = some M → 1 < M) :
    ∃ ρ ∈ lawClass d true cap, ∃ η ∈ lawClass d true cap,
      (∀ k ≤ d, lawMoment ρ k = lawMoment η k) ∧
      (∀ j, lawLaplace ρ (nodes 6 j) = lawLaplace η (nodes 6 j)) ∧
      lawLaplace ρ 8 ≠ lawLaplace η 8 := by
  exact RateMoment.bridge_pair d cap hc

theorem smoothed_identification {Y : Type*}
    (d : ℕ) (fin : Bool) (cap : Option ℝ)
    (hc : ∀ M : ℝ, cap = some M → 1 < M) :
    ∃ τ ∈ lawClass d true cap, ∀ μ ∈ lawClass d fin cap, ∀ ν ∈ lawClass d fin cap,
      lawSummary d μ = lawSummary d ν → ∀ e ∈ Ioc (0 : ℝ) 1, ∀ H : Measure ℝ → Y,
        statisticIdentified d (lawClass d fin cap) H →
        H (lawMix μ τ e) = H (lawMix ν τ e) := by
  exact RateMoment.smoothed_identification d fin cap hc

theorem statistic_identified_iff {Y : Type*}
    [TopologicalSpace Y] [T2Space Y]
    (d : ℕ) (fin : Bool) (cap : Option ℝ) (hc : ∀ M : ℝ, cap = some M → 1 ≤ M)
    (H : Measure ℝ → Y) (hH : mixtureContinuous (lawClass d fin cap) H) :
    statisticIdentified d (lawClass d fin cap) H ↔
      ∃ g : ((Fin (d+1) → ℝ) × ℝ) → Y, ∀ μ ∈ lawClass d fin cap, H μ = g (lawSummary d μ) := by
  exact RateMoment.statistic_identified_iff d fin cap hc H hH

theorem constant_rate_identified (d : ℕ) (fin : Bool) (cap : Option ℝ) :
    statisticIdentified d (lawClass d fin cap) constantRate := by
  exact RateMoment.constant_rate_identified d fin cap

theorem constant_rate_witness (fin : Bool) :
    ∃ μ ∈ lawClass 0 fin none, ∃ ν ∈ lawClass 0 fin none,
      lawSummary 0 μ = lawSummary 0 ν ∧ constantRate μ ≠ constantRate ν := by
  exact RateMoment.constant_rate_witness fin

theorem constant_rate_discontinuous (fin : Bool) :
    ¬ mixtureContinuous (lawClass 0 fin none) constantRate := by
  exact RateMoment.constant_rate_discontinuous fin

theorem strict_transform_pair {μ : Measure ℝ} (hμ : admissible 0 μ) (hn : constantRate μ = 0) :
    lawLaplace μ 4 ^ 2 < lawLaplace μ 8 ∧ lawLaplace μ 8 < lawLaplace μ 4 := by
  exact RateMoment.strict_transform_pair hμ hn

theorem realize_transform_pair {z w : ℝ} (hl : z^2 < w) (hu : w < z) :
    ∃ μ ∈ lawClass 0 true none, lawLaplace μ 4 = z ∧ lawLaplace μ 8 = w := by
  exact RateMoment.realize_transform_pair hl hu

theorem arbitrary_statistic_iff {Y : Type*}
    (fin : Bool) (H : Measure ℝ → Y) :
    statisticIdentified 0 (lawClass 0 fin none) H ↔
      ∃ g : ℝ × ℝ → Y, ∀ μ ∈ lawClass 0 fin none,
        H μ = g (lawLaplace μ 4,constantRate μ) := by
  exact RateMoment.arbitrary_statistic_iff fin H

theorem attainable_iff {M t c : ℝ} (hM : 1 ≤ M) :
    Attainable M t c ↔ 0 ≤ t ∧ Real.exp (-t) ≤ c ∧ c ≤ upperEnvelope M t := by
  exact RateMoment.attainable_iff hM

theorem positive_attainable_iff {M t c : ℝ} (hM : 1 < M) (ht : 0 < t) :
    PositiveAttainable M t c ↔ Real.exp (-t) ≤ c ∧ c < upperEnvelope M t := by
  exact RateMoment.positive_attainable_iff hM ht

theorem moment_one_iff {t c : ℝ} :
    Attainable 1 t c ↔ 0 ≤ t ∧ c = Real.exp (-t) := by
  exact RateMoment.moment_one_iff

theorem attainable_mono {M N t c : ℝ} (hMN : M ≤ N)
    (h : Attainable M t c) : Attainable N t c := by
  exact RateMoment.attainable_mono hMN h

theorem exact_second_iff (positive : Bool) {M t c : ℝ} (hM : 1 < M) (ht : 0 < t) :
    (∃ (n : ℕ) (μ : RateLaw (Fin n)), (positive = true → Positive μ) ∧
       secondMoment μ = M ∧ correlation μ t = c) ↔
      Real.exp (-t) < c ∧ c ≤ upperEnvelope M t ∧ (positive = true → c < upperEnvelope M t) := by
  exact RateMoment.exact_second_iff positive hM ht

theorem two_rates (positive : Bool) {M t c : ℝ} (hM : 1 ≤ M) (ht : 0 ≤ t)
    (hl : Real.exp (-t) ≤ c) (hu : c ≤ upperEnvelope M t)
    (hp : positive = true → 1 < M → 0 < t → c < upperEnvelope M t) :
    ∃ μ : RateLaw (Fin 2), (positive = true → Positive μ) ∧ secondMoment μ ≤ M ∧
      (Real.exp (-t) < c → secondMoment μ = M) ∧ correlation μ t = c := by
  exact RateMoment.two_rates positive hM ht hl hu hp

theorem inverse_level_interval (d : ℕ) {M c u : ℝ} (hM : 1 < M) (hc : 0 < c)
    (hc' : c < 1) (hu : 2 < u) :
    ∃ μ ∈ lawClass d true (some M), ∃ s t : ℝ, 0 < s ∧ s < t ∧ lawLaplace μ s = c ∧
      ∀ y ∈ Icc s t, ∃ ν ∈ lawClass d true (some M),
        (∀ k ≤ d, lawMoment μ k = lawMoment ν k) ∧ lawTripod μ u = lawTripod ν u ∧
        lawLaplace ν y = c := by
  exact RateMoment.inverse_level_interval d hM hc hc' hu

theorem length_region_iff {M t c : ℝ} (hM : 1 ≤ M) (hc : 0 < c) (hc1 : c < 1) :
    Attainable M t c ↔
      -Real.log c ≤ t ∧ (1 - M * (1 - c) ≤ 0 ∨
        t ≤ -Real.log (1 - M * (1 - c)) / M) := by
  exact RateMoment.length_region_iff hM hc hc1

theorem positive_length_iff {M t c : ℝ} (hM : 1 < M) (hc : 0 < c) (hc1 : c < 1) :
    PositiveAttainable M t c ↔
      -Real.log c ≤ t ∧ (1 - M * (1 - c) ≤ 0 ∨
        t < -Real.log (1 - M * (1 - c)) / M) := by
  exact RateMoment.positive_length_iff hM hc hc1

theorem noisy_attainable_iff {M t y ε : ℝ} (hM : 1 ≤ M) (hε : 0 ≤ ε) :
    NoisyAttainable M t y ε ↔
      0 ≤ t ∧ Real.exp (-t) ≤ y + ε ∧ y - ε ≤ upperEnvelope M t := by
  exact RateMoment.noisy_attainable_iff hM hε

theorem inverse_error_bound {ι : Type*} [Fintype ι]
    (μ : RateLaw ι) {M T s t : ℝ}
    (hM : 1 ≤ M) (h2 : secondMoment μ ≤ M)
    (hs : s ∈ Icc 0 T) (ht : t ∈ Icc 0 T) :
    |s - t| ≤ Real.exp (M * T) * |correlation μ s - correlation μ t| := by
  exact RateMoment.inverse_error_bound μ hM h2 hs ht

theorem optimal_local_condition {M T : ℝ} (hM : 1 ≤ M) (hT : 0 ≤ T) :
    IsGreatest {C : ℝ | ∃ (n : ℕ) (μ : RateLaw (Fin n)),
      secondMoment μ ≤ M ∧ C = 1 / tiltedSlope μ T} (Real.exp (M * T)) := by
  exact RateMoment.optimal_local_condition hM hT

theorem inverse_error_with_law_mismatch {ι κ : Type*} [Fintype ι] [Fintype κ]
    (μ : RateLaw ι) (ν : RateLaw κ)
    {M T s t ε η : ℝ} (hM : 1 ≤ M) (h2 : secondMoment μ ≤ M)
    (hs : s ∈ Icc 0 T) (ht : t ∈ Icc 0 T)
    (hlaw : |correlation μ s - correlation ν s| ≤ η)
    (hobs : |correlation ν s - correlation μ t| ≤ ε) :
    |s - t| ≤ Real.exp (M * T) * (η + ε) := by
  exact RateMoment.inverse_error_with_law_mismatch μ ν hM h2 hs ht hlaw hobs

theorem binary_contrast_valid {ι : Type*} [Fintype ι]
    (μ : RateLaw ι) {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ sameProbability μ t ∧ 0 ≤ differentProbability μ t ∧
      sameProbability μ t + differentProbability μ t = 1 ∧
      sameProbability μ t - differentProbability μ t = correlation μ t := by
  exact RateMoment.binary_contrast_valid μ ht

theorem arbitrarily_close_readouts {ε : ℝ} (hε : 0 < ε) :
    ∃ (n : ℕ) (μ : RateLaw (Fin n)), |correlation μ 1 - correlation μ 2| < ε := by
  exact RateMoment.arbitrarily_close_readouts hε

theorem positive_close_readouts {ε : ℝ} (hε : 0 < ε) :
    ∃ μ : RateLaw (Fin 2), Positive μ ∧ |correlation μ 1 - correlation μ 2| < ε := by
  exact RateMoment.positive_close_readouts hε

end RateMomentChallenge
