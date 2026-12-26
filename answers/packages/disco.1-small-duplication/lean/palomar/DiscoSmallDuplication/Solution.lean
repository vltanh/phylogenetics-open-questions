module
public import DiscoSmallDuplication.RootDefs
public import DiscoSmallDuplication.ScanDefs
public import DiscoSmallDuplication.TieDefs
public import DiscoSmallDuplication.BiasDefs
public import DiscoSmallDuplication.CommonDefs
public import DiscoSmallDuplication.Core
public import DiscoSmallDuplication.Risk
public import DiscoSmallDuplication.Counts
public import DiscoSmallDuplication.Table
public import DiscoSmallDuplication.Scan
public import DiscoSmallDuplication.Ties
public import DiscoSmallDuplication.Rare
public import DiscoSmallDuplication.Bias
public import DiscoSmallDuplication.Common
public import DiscoSmallDuplication.Deterministic
public section

namespace DiscoSmallDuplicationChallenge
open MeasureTheory Filter ProbabilityTheory DiscoSmallDuplication
open scoped Topology ENNReal

section
open DiscoSmallDuplication
theorem vote_bound_by_single_species {Copy Species : Type*} [DecidableEq Copy]
    [DecidableEq Species] (fragments : Finset (Finset Copy)) (speciesOf : Copy → Species)
    (x : Species) (allCopies : Finset Copy)
    (contained : ∀ f ∈ fragments, f ⊆ allCopies)
    (disjoint : ∀ f ∈ fragments, ∀ g ∈ fragments, f ≠ g → Disjoint f g)
    (present : ∀ f ∈ fragments, x ∈ f.image speciesOf) :
    fragments.card ≤ (allCopies.filter (fun copy => speciesOf copy = x)).card :=
  DiscoSmallDuplication.vote_bound_by_single_species fragments speciesOf x allCopies contained disjoint present
end

section
open DiscoSmallDuplication
theorem margin_iff_rate_threshold {dup loss total longest shortest : ℝ}
    (hShortest : 0 < shortest) (hLength : 0 < total + longest) :
    0 < scoreMargin dup loss total longest shortest ↔
      dup < rateThreshold loss total longest shortest :=
  DiscoSmallDuplication.margin_iff_rate_threshold hShortest hLength
end

section
open DiscoSmallDuplication
theorem coupled_mean_bound {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {good : Set Ω} (hGoodMeasurable : MeasurableSet good) (envelope : Ω → ℝ)
    (hIntegrable : Integrable envelope P)
    (dup loss total longest shortest : ℝ)
    (hGood : Real.exp (-dup * total - loss * total) * coalescentGap shortest ≤
      ∫ ω in good, envelope ω ∂P)
    (hBad : -(Real.exp (dup * longest) - Real.exp (-dup * total)) ≤
      ∫ ω in goodᶜ, envelope ω ∂P) :
    scoreMargin dup loss total longest shortest ≤ ∫ ω, envelope ω ∂P :=
  DiscoSmallDuplication.coupled_mean_bound P hGoodMeasurable envelope hIntegrable dup loss total longest shortest hGood hBad
end

section
open DiscoSmallDuplication
theorem unique_score_maximizer {Candidate Query : Type*} [Fintype Query]
    (display : Candidate → Query → Topology) (hInjective : Function.Injective display)
    (truth : Candidate) (weight : Query → Topology → ℝ)
    (hStrict : ∀ query split, split ≠ display truth query →
      weight query split < weight query (display truth query)) :
    ∀ rival : Candidate, rival ≠ truth →
      (∑ query, weight query (display rival query)) <
        ∑ query, weight query (display truth query) :=
  DiscoSmallDuplication.unique_score_maximizer display hInjective truth weight hStrict
end

section
open DiscoSmallDuplication
theorem finite_locus_risk {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (n m : Nat) (hm : 0 < m) (gap secondMoment : ℝ)
    (hGap : 0 < gap)
    (scores : Fin (2 * n.choose 4) → Ω → ℝ)
    (expected : Fin (2 * n.choose 4) → ℝ)
    (hMeasurable : ∀ j, Measurable (scores j))
    (hMean : ∀ j, (m : ℝ) * gap ≤ expected j)
    (hCenteredMoment : ∀ j, Integrable (fun ω => (scores j ω - expected j) ^ 2) P)
    (hSecond : ∀ j, (∫ ω, (scores j ω - expected j) ^ 2 ∂P) ≤ (m : ℝ) * secondMoment) :
    P.real {ω | ∃ j, scores j ω ≤ 0} ≤ scoreErrorBound n m gap secondMoment :=
  DiscoSmallDuplication.finite_locus_risk P n m hm gap secondMoment hGap scores expected hMeasurable hMean hCenteredMoment hSecond
end

section
open DiscoSmallDuplication
theorem centered_locus_moment {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (m : ℕ) (X : Fin m → Ω → ℝ)
    (hSquare : ∀ i, MemLp (X i) 2 P)
    (hIndep : Pairwise (fun i j => IndepFun (X i) (X j) P))
    (secondMoment : ℝ) (hSecond : ∀ i, (∫ ω, X i ω ^ 2 ∂P) ≤ secondMoment) :
    let S := fun ω => ∑ i, X i ω
    let a := ∫ ω, S ω ∂P
    Integrable (fun ω => (S ω - a) ^ 2) P ∧
      (∫ ω, (S ω - a) ^ 2 ∂P) ≤ (m : ℝ) * secondMoment :=
  DiscoSmallDuplication.centered_locus_moment P m X hSquare hIndep secondMoment hSecond
end

section
open DiscoSmallDuplication
theorem independent_locus_risk {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (n m : ℕ) (hm : 0 < m) (gap secondMoment : ℝ)
    (hGap : 0 < gap) (X : Fin (2 * n.choose 4) → Fin m → Ω → ℝ)
    (hMeas : ∀ j i, Measurable (X j i))
    (hSquare : ∀ j i, MemLp (X j i) 2 P)
    (hIndep : ∀ j, Pairwise (fun i k => IndepFun (X j i) (X j k) P))
    (hMean : ∀ j i, gap ≤ ∫ ω, X j i ω ∂P)
    (hSecond : ∀ j i, (∫ ω, X j i ω ^ 2 ∂P) ≤ secondMoment) :
    P.real {ω | ∃ j, (∑ i, X j i ω) ≤ 0} ≤ scoreErrorBound n m gap secondMoment :=
  DiscoSmallDuplication.independent_locus_risk P n m hm gap secondMoment hGap X hMeas hSquare hIndep hMean hSecond
end

section
open DiscoSmallDuplication
theorem eventual_dominance {Index : Type*} [Fintype Index]
    (averages actual : Nat → Index → ℝ) (limit : Index → ℝ)
    (hPositive : ∀ j, 0 < limit j)
    (hLower : ∀ m j, averages m j ≤ actual m j)
    (hLimit : ∀ j, Tendsto (fun m => averages m j) atTop (𝓝 (limit j))) :
    ∀ᶠ m in atTop, ∀ j, 0 < actual m j :=
  DiscoSmallDuplication.eventual_dominance averages actual limit hPositive hLower hLimit
end

section
open DiscoSmallDuplication
theorem iid_eventual_dominance {Ω Index : Type*} [MeasurableSpace Ω] [Fintype Index]
    (P : Measure Ω) [IsProbabilityMeasure P] (X : Index → ℕ → Ω → ℝ)
    (hInt : ∀ j, Integrable (X j 0) P)
    (hIndep : ∀ j, Pairwise (fun i k => IndepFun (X j i) (X j k) P))
    (hLaw : ∀ j i, IdentDistrib (X j i) (X j 0) P P)
    (hPositive : ∀ j, 0 < ∫ ω, X j 0 ω ∂P) :
    ∀ᵐ ω ∂P, ∀ᶠ m in atTop, ∀ j, ∀ actual : ℕ → ℝ,
      (∀ i < m, X j i ω ≤ actual i) → 0 < ∑ i ∈ Finset.range m, actual i :=
  DiscoSmallDuplication.iid_eventual_dominance P X hInt hIndep hLaw hPositive
end

section
open DiscoSmallDuplication
theorem five_copy_counts (leftOnTie : Bool) :
    (rankedForests 4 ([0, 1, 2, 3, 4].map GeneTree.tip)).length = 180 ∧
    ((selectedQuartets leftOnTie).filter (· == .ab_cd)).length = 13 ∧
    ((selectedQuartets leftOnTie).filter (· == .ac_bd)).length = 8 ∧
    ((selectedQuartets leftOnTie).filter (· == .ad_bc)).length = 8 :=
  DiscoSmallDuplication.five_copy_counts leftOnTie
end

section
open DiscoSmallDuplication
theorem uniform_mother_counts :
    (motherQuartets.filter (· == .ab_cd)).length = 60 ∧
    (motherQuartets.filter (· == .ac_bd)).length = 60 ∧
    (motherQuartets.filter (· == .ad_bc)).length = 60 :=
  DiscoSmallDuplication.uniform_mother_counts
end

section
open DiscoSmallDuplication
theorem trueRoot_tally :
    enumerate .trueRoot separatePairs = weighted 452 420 420 1408 ∧
    enumerate .trueRoot mergedA = weighted 38 38 38 66 ∧
    enumerate .trueRoot mergedAB = weighted 6 6 6 0 :=
  DiscoSmallDuplication.trueRoot_tally
end

section
open DiscoSmallDuplication
theorem internal_tally :
    enumerate .internal separatePairs = weighted 492 840 840 528 ∧
    enumerate .internal mergedA = weighted 36 60 60 24 ∧
    enumerate .internal mergedAB = weighted 6 6 6 0 :=
  DiscoSmallDuplication.internal_tally
end

section
open DiscoSmallDuplication
theorem allEdges_tally :
    enumerate .allEdges separatePairs = weighted 588 864 864 384 ∧
    enumerate .allEdges mergedA = weighted 60 60 60 0 ∧
    enumerate .allEdges mergedAB = weighted 6 6 6 0 :=
  DiscoSmallDuplication.allEdges_tally
end

section
open DiscoSmallDuplication
theorem coalescent_start :
    scanTable false separatePairs = weighted 508 848 848 496 ∧
    scanTable false mergedA = weighted 44 60 60 16 ∧
    scanTable false mergedAB = weighted 6 6 6 0 :=
  DiscoSmallDuplication.coalescent_start
end

section
open DiscoSmallDuplication
theorem uniform_start :
    scanTable true separatePairs = ⟨840*1604,840*2552,840*2552,2520*464,0⟩ ∧
    scanTable true mergedA = ⟨840*140,2520*60,2520*60,840*40,0⟩ ∧
    scanTable true mergedAB = weighted 6 6 6 0 :=
  DiscoSmallDuplication.uniform_start
end

section
open DiscoSmallDuplication
theorem singleton_symmetry :
    oneSpecies.all (fun g => equalScores (enumerate .internal g) &&
      equalScores (enumerate .trueRoot g) && equalScores (enumerate .allEdges g) &&
      equalScores (scanTable false g) && equalScores (scanTable true g)) = true :=
  DiscoSmallDuplication.singleton_symmetry
end

section
open DiscoSmallDuplication
theorem ambiguity_tally :
    edgeClasses separatePairs = ⟨492,192,1632,384,0⟩ ∧
    edgeClasses mergedA = ⟨36,48,96,0,0⟩ ∧
    edgeClasses mergedAB = ⟨6,0,12,0,0⟩ :=
  DiscoSmallDuplication.ambiguity_tally
end

section
open DiscoSmallDuplication
theorem tie_coefficient (θ : ℝ) :
    ((492+192*θ)-(1632+192*(1-θ))/2)/2700 -
      2*((36+48*θ)-(96+48*(1-θ))/2)/180 = (55-156*θ)/225 :=
  DiscoSmallDuplication.tie_coefficient θ
end

section
open DiscoSmallDuplication
theorem deterministic_separation (j : ℕ) :
    1/5400 ≤ |(55-156*((j : ℝ)/288))/225| :=
  DiscoSmallDuplication.deterministic_separation j
end

section
open DiscoSmallDuplication
theorem terminal_birth_tail (d : ℝ) (hd : 0 < d) (hu : d ≤ 1/1000) :
    let q := 1 - Real.exp (-d)
    let T := fun n : ℕ => ((n + 10).choose 7 : ℝ) * q ^ (n + 3)
    Summable T ∧ Real.exp (-4*d) * (∑' n, T n) < 121 * d ^ 3 :=
  DiscoSmallDuplication.terminal_birth_tail d hd hu
end

section
open DiscoSmallDuplication
theorem geometric_copy_moments (u : ℝ) (hp : 0 < u) (hu : u ≤ 1) :
    HasSum (fun k : ℕ => (k + 1 : ℝ) * (u * (1 - u) ^ k)) (1 / u) ∧
    HasSum (fun k : ℕ => (k + 1 : ℝ) ^ 2 * (u * (1 - u) ^ k)) ((2 - u) / u ^ 2) :=
  DiscoSmallDuplication.geometric_copy_moments u hp hu
end

section
open DiscoSmallDuplication
theorem interior_birth_error (d : ℝ) (hd : 0 ≤ d) (hu : d ≤ 1/1000) :
    let x := d ^ 4
    let u := Real.exp (-x)
    1 / 2 ≤ Real.exp (-2 * x) ∧ (2 - u) / u ^ 2 ≤ 1 + 4 * x ∧
    1 - 2 * x ≤ u ^ 2 ∧ Real.exp (4 * d) ≤ 2 ∧
    Real.exp (4 * d) * (((2 - u) / u ^ 2) ^ 2 - u ^ 2) ≤ 22 * x :=
  DiscoSmallDuplication.interior_birth_error d hd hu
end

section
open DiscoSmallDuplication
theorem terminal_fifth_moment (d : ℝ) (hd : 0 ≤ d) (hu : d ≤ 1/1000) :
    let u := Real.exp (-(d * (1 + d ^ 3)))
    let f := fun k : ℕ => (k + 1 : ℝ) ^ 5 * (u * (1 - u) ^ k)
    32 * (1 - u) ≤ 1 / 2 ∧ Summable f ∧ ∑' k, f k ≤ 2 :=
  DiscoSmallDuplication.terminal_fifth_moment d hd hu
end

section
open DiscoSmallDuplication
theorem four_species_fifth (Z : Fin 4 → ℝ) (hn : ∀ i, 0 ≤ Z i) :
    (∑ i, Z i) ^ 5 ≤ 4 ^ 4 * ∑ i, Z i ^ 5 :=
  DiscoSmallDuplication.four_species_fifth Z hn
end

section
open DiscoSmallDuplication
theorem loss_mark_error {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (Z : Fin 4 → Ω → ℝ) (μ : ℝ) (hu : 0 ≤ μ)
    (meas : ∀ i, AEMeasurable (Z i) P) (hn : ∀ i, ∀ᵐ ω ∂P, 0 ≤ Z i ω)
    (hi : ∀ i, Integrable (fun ω => Z i ω ^ 5) P)
    (hZ : ∀ i, (∫ ω, Z i ω ^ 5 ∂P) ≤ 2) :
    let L := fun ω => ∑ i, Z i ω
    Integrable (fun ω => L ω ^ 5) P ∧ (∫ ω, L ω ^ 5 ∂P) ≤ 2048 ∧
      4 * μ * (∫ ω, L ω ^ 5 ∂P) ≤ 8192 * μ :=
  DiscoSmallDuplication.loss_mark_error P Z μ hu meas hn hi hZ
end

section
open DiscoSmallDuplication
theorem conditional_loss_error (Z : Fin 4 → ℝ) (hn : ∀ i, 0 ≤ Z i)
    (μ H : ℝ) (hu : 0 ≤ μ) (hlen : H ≤ 2 * ∑ i, Z i) :
    2 * (∏ i, Z i) * (1 - Real.exp (-(μ * H))) ≤ 4 * μ * (∑ i, Z i) ^ 5 :=
  DiscoSmallDuplication.conditional_loss_error Z hn μ H hu hlen
end

section
open DiscoSmallDuplication
theorem terminal_birth_coefficient (s : ℕ) :
    (∑ a ∈ Finset.range (s + 1), (s - a + 1) *
      ∑ b ∈ Finset.range (a + 1), (a - b + 1) *
        ∑ c ∈ Finset.range (b + 1), (b - c + 1) * (c + 1)) = (s + 7).choose 7 :=
  DiscoSmallDuplication.terminal_birth_coefficient s
end

section
open DiscoSmallDuplication
theorem geometric_loss_error {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (K : Fin 4 → Ω → ℕ) (H : Ω → ℝ)
    (d μ : ℝ) (hd : 0 ≤ d) (hd' : d ≤ 1/1000) (hu : 0 ≤ μ)
    (meas : ∀ i, Measurable (K i)) (measH : Measurable H)
    (law : ∀ i k, P.real {ω | K i ω = k} =
      Real.exp (-(d * (1 + d ^ 3))) * (1 - Real.exp (-(d * (1 + d ^ 3)))) ^ k)
    (len : ∀ᵐ ω ∂P, 0 ≤ H ω ∧ H ω ≤ 2 * ∑ i, ((K i ω : ℝ) + 1)) :
    let C := fun ω => ∏ i, ((K i ω : ℝ) + 1)
    let B := fun ω => 2 * C ω * (1 - Real.exp (-(μ * H ω)))
    Integrable B P ∧ (∫ ω, B ω ∂P) ≤ 8192 * μ :=
  DiscoSmallDuplication.geometric_loss_error P K H d μ hd hd' hu meas measH law len
end

section
open DiscoSmallDuplication
theorem interior_birth_expectation {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (X Y : Ω → ℕ) (d : ℝ) (hd : 0 ≤ d) (hu : d ≤ 1/1000)
    (measX : Measurable X) (measY : Measurable Y) (indep : ProbabilityTheory.IndepFun X Y P)
    (lawX : ∀ k, P.real {ω | X ω = k} =
      Real.exp (-(d ^ 4)) * (1 - Real.exp (-(d ^ 4))) ^ k)
    (lawY : ∀ k, P.real {ω | Y ω = k} =
      Real.exp (-(d ^ 4)) * (1 - Real.exp (-(d ^ 4))) ^ k) :
    let S := {ω | X ω = 0 ∧ Y ω = 0}
    let F := fun ω => ((X ω : ℝ) + 1) ^ 2 * ((Y ω : ℝ) + 1) ^ 2
    P.real S = Real.exp (-2 * d ^ 4) ∧ Integrable F P ∧
      Real.exp (4 * d) * (∫ ω in Sᶜ, F ω ∂P) ≤ 22 * d ^ 4 :=
  DiscoSmallDuplication.interior_birth_expectation P X Y d hd hu measX measY indep lawX lawY
end

section
open DiscoSmallDuplication
theorem pair_weight_identity (a b r p₁ p₂ : ℝ) :
    pairWeight a b r p₁ p₁ + pairWeight a b r p₂ p₂ - 2*pairWeight a b r p₁ p₂ =
      (a-2*b)*(p₁-p₂)^2 :=
  DiscoSmallDuplication.pair_weight_identity a b r p₁ p₂
end

section
open DiscoSmallDuplication
theorem reversed_pair_weight_identity (a b r p₁ p₂ : ℝ) :
    2*pairWeight a b r p₁ p₂ - pairWeight a b r p₁ p₁ - pairWeight a b r p₂ p₂ =
      (2*b-a)*(p₁-p₂)^2 :=
  DiscoSmallDuplication.reversed_pair_weight_identity a b r p₁ p₂
end

section
open DiscoSmallDuplication
theorem bias_coefficients :
    ((452-420 : ℝ)/2700 - 2*0 = 8/675) ∧
    ((492-840 : ℝ)/2700 - 2*((36-60)/180) = 31/225) ∧
    ((588-864 : ℝ)/2700 - 2*((60-60)/180) = -(23/225)) ∧
    (8/675 : ℝ) ≤ 31/225 ∧ (8/675 : ℝ) ≤ 23/225 :=
  DiscoSmallDuplication.bias_coefficients
end

section
open DiscoSmallDuplication
theorem reference_lower (d k : ℝ) (positive : 0 < d) (small : d ≤ 1/10^7)
    (hk : 8/675 ≤ k) :
    d^2 / 10800 < referenceGap d k :=
  DiscoSmallDuplication.reference_lower d k positive small hk
end

section
open DiscoSmallDuplication
theorem positive_loss_gap (d k pI resolved pure withLoss : ℝ)
    (positive : 0 < d) (small : d ≤ 1/10^7) (hk : 8/675 ≤ k)
    (mass : pI = Real.exp (-2*d*d^3))
    (conditional : referenceGap d k - 120*d^3 - 121*d^3 ≤ resolved)
    (birth : pI * resolved - 22*d^4 ≤ pure)
    (loss : pure - 8192*d^4 ≤ withLoss) :
    d^2 / 30000 < withLoss :=
  DiscoSmallDuplication.positive_loss_gap d k pI resolved pure withLoss positive small hk mass conditional birth loss
end

section
open DiscoSmallDuplication
theorem pair_cross_identity (a b r pA pB pC pD : ℝ) :
    pairWeight a b r pA pC + pairWeight a b r pB pD -
      pairWeight a b r pA pB - pairWeight a b r pC pD =
      (a-2*b)*(pA-pD)*(pC-pB) :=
  DiscoSmallDuplication.pair_cross_identity a b r pA pB pC pD
end

section
open DiscoSmallDuplication
theorem reversed_pair_cross_identity (a b r pA pB pC pD : ℝ) :
    pairWeight a b r pA pD + pairWeight a b r pB pC -
      pairWeight a b r pA pB - pairWeight a b r pC pD =
      (2*b-a)*(pA-pC)*(pB-pD) :=
  DiscoSmallDuplication.reversed_pair_cross_identity a b r pA pB pC pD
end

section
open DiscoSmallDuplication
theorem common_coefficients :
    ((508-848 : ℝ)/2700 - 2*((44-60)/180) = 7/135) ∧
    ((1604-2552 : ℝ)/8100 - 2*((140-180)/540) = 7/225) ∧
    (8/675 : ℝ) ≤ 7/135 ∧ (8/675 : ℝ) ≤ 7/225 :=
  DiscoSmallDuplication.common_coefficients
end

section
open DiscoSmallDuplication
theorem common_lower (d k : ℝ) (reverse : Bool) (positive : 0 < d) (small : d ≤ 1/10^7)
    (hk : 8/675 ≤ k) : d^2 / 10800 < commonGap d k reverse :=
  DiscoSmallDuplication.common_lower d k reverse positive small hk
end

section
open DiscoSmallDuplication
theorem common_loss_gap (d k pI resolved pure withLoss : ℝ) (reverse : Bool)
    (positive : 0 < d) (small : d ≤ 1/10^7) (hk : 8/675 ≤ k)
    (mass : pI = Real.exp (-2*d*d^3))
    (conditional : commonGap d k reverse - 120*d^3 - 121*d^3 ≤ resolved)
    (birth : pI * resolved - 22*d^4 ≤ pure)
    (loss : pure - 8192*d^4 ≤ withLoss) :
    d^2 / 30000 < withLoss :=
  DiscoSmallDuplication.common_loss_gap d k pI resolved pure withLoss reverse positive small hk mass conditional birth loss
end

section
open DiscoSmallDuplication
theorem small_coefficient_lower (d k : ℝ) (reverse : Bool)
    (positive : 0 < d) (small : d ≤ 1/10^9) (hk : 1/5400 ≤ k) :
    d^2/691200 < commonGap d k reverse :=
  DiscoSmallDuplication.small_coefficient_lower d k reverse positive small hk
end

section
open DiscoSmallDuplication
theorem deterministic_loss_gap (d k pI resolved pure withLoss : ℝ) (reverse : Bool)
    (positive : 0 < d) (small : d ≤ 1/10^9) (hk : 1/5400 ≤ k)
    (mass : pI = Real.exp (-2*d*d^3))
    (conditional : commonGap d k reverse - 120*d^3 - 121*d^3 ≤ resolved)
    (birth : pI * resolved - 22*d^4 ≤ pure)
    (loss : pure - 8192*d^4 ≤ withLoss) :
    d^2 / 2000000 < withLoss :=
  DiscoSmallDuplication.deterministic_loss_gap d k pI resolved pure withLoss reverse positive small hk mass conditional birth loss
end

end DiscoSmallDuplicationChallenge
