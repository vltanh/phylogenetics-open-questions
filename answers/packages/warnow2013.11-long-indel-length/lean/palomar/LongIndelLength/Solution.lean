module

public import LongIndelLength.Main

@[expose] public section

open LongIndelLength MeasureTheory Finset Filter
open scoped Topology

namespace LongIndelLengthChallenge

theorem true_pair_determinant {q : ℕ} (stationary : Fin q → ℝ)
    (ancestralToA ancestralToB : JointTable q) :
    (jointTable stationary ancestralToA ancestralToB).det =
      (∏ i, stationary i) * ancestralToA.det * ancestralToB.det :=
  LongIndelLengthProof.true_pair_determinant stationary ancestralToA ancestralToB

theorem matching_error {Pair State : Type*} [DecidableEq Pair] [DecidableEq State]
    (truth estimated : Finset Pair) (hTruth : truth.Nonempty) (hEst : estimated.Nonempty)
    (letters : Pair → State) (symbol : State) :
    |frequency truth letters symbol - frequency estimated letters symbol| ≤
      alignmentTolerance truth estimated :=
  LongIndelLengthProof.matching_error truth estimated hTruth hEst letters symbol

theorem determinant_lipschitz {q : ℕ} (left right : JointTable q)
    (hLeft : jointProbability left) (hRight : jointProbability right) :
    |left.det - right.det| ≤ entrywiseDist left right :=
  LongIndelLengthProof.determinant_lipschitz left right hLeft hRight

theorem logdet_perturbation {q : ℕ} (truth estimate : JointTable q)
    (hTruth : jointProbability truth) (hEstimate : jointProbability estimate)
    (rho w : ℝ) (hRho : 0 < rho) (hW : 0 < w)
    (hFloor : rho ≤ truth.det)
    (hEntries : ∀ i j, |truth i j - estimate i j| ≤ entryTolerance q rho w)
    (hq : 0 < q) :
    0 < estimate.det ∧ |logDet truth - logDet estimate| ≤ w / 4 :=
  LongIndelLengthProof.logdet_perturbation truth estimate hTruth hEstimate rho w hRho hW hFloor hEntries hq

theorem quartet_order (trueSmall trueRival estimateSmall estimateRival width : ℝ)
    (hWidth : 0 < width) (hGap : 2 * width ≤ trueRival - trueSmall)
    (hSmall : |trueSmall - estimateSmall| ≤ width / 2)
    (hRival : |trueRival - estimateRival| ≤ width / 2) :
    estimateSmall < estimateRival :=
  LongIndelLengthProof.quartet_order trueSmall trueRival estimateSmall estimateRival width hWidth hGap hSmall hRival

theorem capped_jump (z jump cap : ℝ) (hZ : 0 < z ∧ z ≤ 1)
    (hCap : 0 < cap) (hJump : 0 ≤ jump ∧ jump ≤ cap) :
    z ^ (-jump / cap) - 1 ≤ (jump / cap) * (z⁻¹ - 1) :=
  LongIndelLengthProof.capped_jump z jump cap hZ hCap hJump

theorem light_tail_jump (s jump length : ℝ) (hS : 0 ≤ s)
    (hLength : 0 < length) (hJump : 0 ≤ jump ∧ jump ≤ length) :
    Real.exp (s * jump) - 1 ≤ (jump / length) * (Real.exp (s * length) - 1) :=
  LongIndelLengthProof.light_tail_jump s jump length hS hLength hJump

theorem capped_lower_tail {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (survivors : Ω → ℝ) (hMeas : Measurable survivors)
    (rootLength cap survival epsilon : ℝ)
    (hRoot : 0 < rootLength) (hCap : 0 < cap) (hSurvival : 0 < survival ∧ survival ≤ 1)
    (hEpsilon : 0 < epsilon ∧ epsilon < 1)
    (hMoment : ∀ theta ≥ 0,
      Integrable (fun x => Real.exp (-theta * survivors x / cap)) P ∧
      (∫ x, Real.exp (-theta * survivors x / cap) ∂P) ≤
        cappedMoment rootLength cap survival theta) :
    P.real {x | survivors x ≤ (1 - epsilon) * rootLength * survival} ≤
      cappedFailure rootLength cap survival epsilon :=
  LongIndelLengthProof.capped_lower_tail P survivors hMeas rootLength cap survival epsilon hRoot hCap hSurvival hEpsilon hMoment

theorem light_tail_lower_bound {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (survivors : Ω → ℝ) (hMeas : Measurable survivors)
    (rootLength survival epsilon theta : ℝ)
    (hRoot : 0 < rootLength) (hSurvival : 0 < survival ∧ survival ≤ 1)
    (hEpsilon : 0 < epsilon ∧ epsilon < 1) (hTheta : 0 < theta)
    (hIntegrable : Integrable (fun x => Real.exp (-theta * survivors x)) P)
    (hMoment : (∫ x, Real.exp (-theta * survivors x) ∂P) ≤
      Real.exp (-rootLength * theta * survival * (1 - epsilon / 2))) :
    P.real {x | survivors x ≤ (1 - epsilon) * rootLength * survival} ≤
      lightTailFailure rootLength survival epsilon theta :=
  LongIndelLengthProof.light_tail_lower_bound P survivors hMeas rootLength survival epsilon theta hRoot hSurvival hEpsilon hTheta hIntegrable hMoment

theorem second_moment_lower_bound {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (survivors martingale : Ω → ℝ)
    (hMeas : Measurable survivors) (hMartingale : Measurable martingale)
    (rootLength exposure epsilon integratedSecond : ℝ)
    (hRoot : 0 < rootLength) (hEpsilon : 0 < epsilon)
    (hDrift : ∀ x, rootLength + martingale x ≤ Real.exp exposure * survivors x)
    (hIntegrable : Integrable (fun x => martingale x ^ 2) P)
    (hSecond : (∫ x, martingale x ^ 2 ∂P) ≤
      rootLength * Real.exp (2 * exposure) * integratedSecond) :
    P.real {x | survivors x ≤ (1 - epsilon) * rootLength * Real.exp (-exposure)} ≤
      secondMomentFailure exposure integratedSecond rootLength epsilon :=
  LongIndelLengthProof.second_moment_lower_bound P survivors martingale hMeas hMartingale rootLength exposure epsilon integratedSecond hRoot hEpsilon hDrift hIntegrable hSecond

theorem conditional_error_union {Ω Pair : Type*} [MeasurableSpace Ω] [Fintype Pair]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (wrong toleranceHolds : Set Ω) (bad : Pair → Set Ω)
    (alphabet : ℕ) (coverage tolerance : Pair → ℝ) (entryLimit : ℝ)
    (hBad : ∀ j, MeasurableSet (bad j))
    (hInclusion : wrong ∩ toleranceHolds ⊆ ⋃ j, bad j)
    (hBounds : ∀ j, P.real (bad j) ≤
      2 * (alphabet : ℝ) ^ 2 * Real.exp (-2 * coverage j * (entryLimit - tolerance j) ^ 2)) :
    P.real (wrong ∩ toleranceHolds) ≤
      conditionalFailure alphabet coverage tolerance entryLimit :=
  LongIndelLengthProof.conditional_error_union P wrong toleranceHolds bad alphabet coverage tolerance entryLimit hBad hInclusion hBounds

theorem root_length_requirement (pairs alphabet : ℕ)
    (rootLength survival exponent entryMargin delta : ℝ)
    (hPairs : 0 < pairs) (hAlphabet : 0 < alphabet)
    (hSurvival : 0 < survival) (hExponent : 0 < exponent)
    (hMargin : 0 < entryMargin) (hDelta : 0 < delta ∧ delta < 1)
    (hLength : lengthNeeded pairs alphabet survival exponent entryMargin delta ≤ rootLength) :
    (pairs : ℝ) * Real.exp (-rootLength * survival * exponent) +
        2 * (pairs : ℝ) * (alphabet : ℝ) ^ 2 *
          Real.exp (-rootLength * survival * entryMargin ^ 2) ≤ delta :=
  LongIndelLengthProof.root_length_requirement pairs alphabet rootLength survival exponent entryMargin delta hPairs hAlphabet hSurvival hExponent hMargin hDelta hLength

theorem history_bound {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {m n : ℕ} (low : Fin m → Set Ω) (long : Fin n → Set Ω)
    (risk : Ω → ℝ) (hi : Integrable risk P) (hr : ∀ ω, risk ω ≤ 1)
    (hLow : ∀ i, MeasurableSet (low i)) (hLong : ∀ i, MeasurableSet (long i))
    (a b c : ℝ) (hc : 0 ≤ c)
    (ha : ∀ i, P.real (low i) ≤ a) (hb : ∀ i, P.real (long i) ≤ b)
    (hcond : ∀ ω, (∀ i, ω ∉ low i) → (∀ j, ω ∉ long j) → risk ω ≤ c) :
    (∫ ω, risk ω ∂P) ≤ m*a + n*b + c :=
  LongIndelLengthProof.history_bound P low long risk hi hr hLow hLong a b c hc ha hb hcond

theorem estimated_length (m n q : ℕ) (hm : 0 < m) (hn : 0 < n) (hq : 0 < q)
    (L b cD cI cS δ : ℝ) (hd : 0 < δ) (hD : 0 < cD) (hI : 0 < cI) (hS : 0 < cS)
    (hL : max (Real.log (3*m/δ)/cD)
      (max (Real.log (3*n*Real.exp b/δ)/cI) (Real.log (6*m*(q:ℝ)^2/δ)/cS)) ≤ L) :
    m * Real.exp (-L*cD) + n * (Real.exp b * Real.exp (-L*cI)) +
      2 * m * (q:ℝ)^2 * Real.exp (-L*cS) ≤ δ :=
  LongIndelLengthProof.estimated_length m n q hm hn hq L b cD cI cS δ hd hD hI hS hL

theorem observed_search_size (N M K L : ℕ) (hL : 0 < L)
    (κ : ℝ) (hk : 0 < κ) (hk' : κ < 1)
    (hK : (1-κ/4)*L ≤ K) (hN : K ≤ N) (hM : K ≤ M)
    (hu : (min N M : ℕ) ≤ (1+κ/4)*(L:ℝ)) :
    let T := ⌈(1-κ/2) * (min N M : ℕ)⌉₊
    0 < T ∧ T ≤ K ∧ (1-κ)*L ≤ T :=
  LongIndelLengthProof.observed_search_size N M K L hL κ hk hk' hK hN hM hu

theorem path_frequency_bound {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {T : ℕ} (hT : 0 < T) (obs : Ω → ℝ) (center u : ℝ)
    (hu : 0 ≤ u) (h : pathFrequency P T obs center) :
    P.real {ω | u ≤ |center - obs ω|} ≤ 2 * Real.exp (-(T : ℝ)*u^2) :=
  LongIndelLengthProof.path_frequency_bound P hT obs center u hu h

theorem true_frequency_bound {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {T : ℕ} (hT : 0 < T) (obs : Ω → ℝ) (center u : ℝ)
    (hu : 0 ≤ u) (X : Fin T → Ω → ℝ) (hind : independentClass P X)
    (hsum : ∀ ω, T * obs ω = ∑ i, X i ω)
    (hmean : T * center = ∑ i, ∫ x, X i x ∂P) :
    P.real {ω | u ≤ |center - obs ω|} ≤ 2 * Real.exp (-2*T*u^2) :=
  LongIndelLengthProof.true_frequency_bound P hT obs center u hu X hind hsum hmean

theorem start_budget {I : Type*} [Fintype I] (N L k : ℕ) (ν : ℝ)
    (hν : 0 ≤ ν) (rate : I → ℝ) (jump : I → ℕ)
    (hr : ∀ i, rate i ≤ ν)
    (hj : ∀ i, jump i ≤ min k L)
    (hcount : (∑ i, jump i) ≤ N*k) :
    (∑ i, rate i * (jump i : ℝ)^2) ≤ N * ((min k L : ℕ) * ((k : ℝ)*ν)) :=
  LongIndelLengthProof.start_budget N L k ν hν rate jump hr hj hcount

theorem truncated_summable (ν : ℕ → ℝ) (hν : ∀ k, 0 ≤ ν k)
    (h : Summable fun k : ℕ => (k : ℝ) * ν k) (L : ℕ) :
    Summable (fun k : ℕ => (min k L : ℕ) * ((k : ℝ) * ν k)) :=
  LongIndelLengthProof.truncated_summable ν hν h L

theorem truncated_vanishes (ν : ℕ → ℝ) (hν : ∀ k, 0 ≤ ν k)
    (h : Summable fun k : ℕ => (k : ℝ) * ν k) :
    Tendsto (fun L : ℕ => truncatedSecond ν L / L) atTop (𝓝 0) :=
  LongIndelLengthProof.truncated_vanishes ν hν h

theorem first_moment_consistency (ν : ℕ → ℝ) (hν : ∀ k, 0 ≤ ν k)
    (h : Summable fun k : ℕ => (k : ℝ) * ν k)
    (H ε : ℝ) (risk : ℕ → ℝ)
    (hr : ∀ L : ℕ, 0 < L → 0 ≤ risk L ∧
      risk L ≤ secondMomentFailure H (truncatedSecond ν L) L ε) :
    Tendsto risk atTop (𝓝 0) :=
  LongIndelLengthProof.first_moment_consistency ν hν h H ε risk hr

theorem insertion_first_moment (ν : ℕ → ℝ) (hν : ∀ k, 0 ≤ ν k)
    (h : Summable fun k : ℕ => (k : ℝ) * ν k)
    (σ b₁ : ℝ) (hgap : (1+σ)*b₁ < σ) :
    (∀ᶠ L : ℕ in atTop, 0 < σ*L - ((1+σ)*L+1)*b₁) ∧
    Tendsto (fun L : ℕ => ((1+σ)*L+1)*truncatedSecond ν L /
      (σ*L - ((1+σ)*L+1)*b₁)^2) atTop (𝓝 0) :=
  LongIndelLengthProof.insertion_first_moment ν hν h σ b₁ hgap

theorem entry_perturbation {q : ℕ} (truth estimate : JointTable q)
    (hTruth : jointProbability truth) (hEstimate : jointProbability estimate)
    (u : ℝ) (hEntries : ∀ i j, |truth i j - estimate i j| ≤ u) :
    |truth.det - estimate.det| ≤ (q : ℝ)^2 * u :=
  LongIndelLengthProof.entry_perturbation truth estimate hTruth hEstimate u hEntries

theorem independent_mix_det {q : ℕ} (hq : 2 ≤ q) (Q : JointTable q) (hQ : jointProbability Q)
    (r : ℝ) : (independentMix Q r).det = r^(q-1) * Q.det :=
  LongIndelLengthProof.independent_mix_det hq Q hQ r

theorem selected_logdet {q : ℕ} {I : Type*} (hq : 2 ≤ q)
    (Q : JointTable q) (hQ : jointProbability Q)
    (r : I → ℝ) (hr : ∀ i, 0 ≤ r i ∧ r i ≤ 1) (hgood : ∃ i, r i = 1)
    (A : I → JointTable q) (hA : ∀ i, jointProbability (A i))
    (z : I) (hz : ∀ i, (A i).det ≤ (A z).det)
    (rho w : ℝ) (hRho : 0 < rho) (hW : 0 < w) (hFloor : rho ≤ Q.det)
    (hEntries : ∀ i a b, |independentMix Q (r i) a b - A i a b| ≤ entryTolerance q rho w) :
    0 < (A z).det ∧ |logDet Q - logDet (A z)| ≤ w / 4 :=
  LongIndelLengthProof.selected_logdet hq Q hQ r hr hgood A hA z hz rho w hRho hW hFloor hEntries

theorem search_logdet_bound {Ω I : Type*} [MeasurableSpace Ω] [Fintype I]
    (P : Measure Ω) [IsProbabilityMeasure P] {q T : ℕ} (hq : 2 ≤ q) (hT : 0 < T)
    (Q : JointTable q) (hQ : jointProbability Q)
    (r : I → ℝ) (hr : ∀ i, 0 ≤ r i ∧ r i ≤ 1) (hgood : ∃ i, r i = 1)
    (A : Ω → I → JointTable q) (hA : ∀ ω i, jointProbability (A ω i))
    (hpath : ∀ i a b, pathFrequency P T (fun ω => A ω i a b) (independentMix Q (r i) a b))
    (z : Ω → I) (hz : ∀ ω i, (A ω i).det ≤ (A ω (z ω)).det)
    (rho w : ℝ) (hRho : 0 < rho) (hW : 0 < w) (hFloor : rho ≤ Q.det) :
    P.real {ω | ¬(0 < (A ω (z ω)).det ∧ |logDet Q - logDet (A ω (z ω))| ≤ w/4)} ≤
      searchFailure (Fintype.card I) q T (entryTolerance q rho w) :=
  LongIndelLengthProof.search_logdet_bound P hq hT Q hQ r hr hgood A hA hpath z hz rho w hRho hW hFloor

theorem search_exponent {N M T L : ℕ} (hTN : T ≤ N) (hTM : T ≤ M)
    (κ : ℝ) (hk : 0 < κ) (hk' : κ < 1)
    (hl : (1-κ)*L ≤ T) (hu : (N:ℝ) ≤ (1+κ)*L) (hv : (M:ℝ) ≤ (1+κ)*L)
    (q : ℕ) (u : ℝ) :
    searchFailure (Fintype.card (WordMatch N M T)) q T u ≤
      2 * (q:ℝ)^2 * Real.exp (-L*((1-κ)*u^2 - searchCost κ)) :=
  LongIndelLengthProof.search_exponent hTN hTM κ hk hk' hl hu hv q u

theorem insertion_tail_bound {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (bad : Set Ω) (insertions : Ω → ℝ)
    (L κ s b : ℝ) (hs : 0 < s)
    (hbad : ∀ ω ∈ bad, κ * L ≤ insertions ω)
    (hint : Integrable (fun ω => Real.exp (s * insertions ω)) P)
    (hmgf : (∫ ω, Real.exp (s * insertions ω) ∂P) ≤
      Real.exp (((1+κ)*L + 1)*b)) :
    P.real bad ≤ Real.exp b * Real.exp (-L*(s*κ-(1+κ)*b)) :=
  LongIndelLengthProof.insertion_tail_bound P bad insertions L κ s b hs hbad hint hmgf

theorem insertion_second_bound {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (bad : Set Ω) (count martingale : Ω → ℝ)
    (L σ b₁ V : ℝ) (hgap : 0 < σ*L - ((1+σ)*L+1)*b₁)
    (hcross : ∀ ω ∈ bad, σ*L ≤ count ω)
    (hcomp : ∀ ω, count ω ≤ ((1+σ)*L+1)*b₁ + martingale ω)
    (hint : Integrable (fun ω => martingale ω ^ 2) P)
    (hsecond : (∫ ω, martingale ω ^ 2 ∂P) ≤ ((1+σ)*L+1)*V) :
    P.real bad ≤ ((1+σ)*L+1)*V / (σ*L - ((1+σ)*L+1)*b₁)^2 :=
  LongIndelLengthProof.insertion_second_bound P bad count martingale L σ b₁ V hgap hcross hcomp hint hsecond

theorem ordered_coloring {T : ℕ} (R : Fin T → Fin T → Prop) (h : orderedTruth R) :
    ∃ χ : Fin T → Bool, ∀ i j, χ i = χ j → R i j → i = j :=
  LongIndelLengthProof.ordered_coloring R h

theorem estimated_alignment_bound {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {N M q T : ℕ} (hq : 2 ≤ q) (hT : 0 < T)
    (R : Fin N → Fin M → Prop) [DecidableRel R] (hR : orderedTruth R)
    (Q : JointTable q) (hQ : jointProbability Q)
    (x : Fin N → Ω → Fin q) (y : Fin M → Ω → Fin q) (hlaw : wordLaw P R Q x y)
    (hgood : ∃ c : WordMatch N M T, ∀ i, R (c.left i) (c.right i))
    (z : Ω → WordMatch N M T)
    (hz : ∀ ω (c : WordMatch N M T), (empiricalTable x y ω c).det ≤ (empiricalTable x y ω (z ω)).det)
    (rho w : ℝ) (hRho : 0 < rho) (hW : 0 < w) (hFloor : rho ≤ Q.det) :
    P.real {ω | ¬(0 < (empiricalTable x y ω (z ω)).det ∧
      |logDet Q - logDet (empiricalTable x y ω (z ω))| ≤ w/4)} ≤
      searchFailure (Fintype.card (WordMatch N M T)) q T (entryTolerance q rho w) :=
  LongIndelLengthProof.estimated_alignment_bound P hq hT R hR Q hQ x y hlaw hgood z hz rho w hRho hW hFloor

theorem supplied_alignment_bound {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {N M q T : ℕ} (hq : 0 < q) (hT : 0 < T)
    (R : Fin N → Fin M → Prop) [DecidableRel R] (hR : orderedTruth R)
    (Q : JointTable q) (hQ : jointProbability Q)
    (x : Fin N → Ω → Fin q) (y : Fin M → Ω → Fin q) (hlaw : wordLaw P R Q x y)
    (c : WordMatch N M T) (hc : ∀ i, R (c.left i) (c.right i))
    (rho w : ℝ) (hRho : 0 < rho) (hW : 0 < w) (hFloor : rho ≤ Q.det)
    (η : ℝ) (hη : η < entryTolerance q rho w)
    (E : Set Ω) (A : Ω → JointTable q) (hA : ∀ ω ∈ E, jointProbability (A ω))
    (ha : ∀ ω ∈ E, ∀ a b, |empiricalTable x y ω c a b - A ω a b| ≤ η) :
    P.real ({ω | ¬(0 < (A ω).det ∧ |logDet Q - logDet (A ω)| ≤ w/4)} ∩ E) ≤
      2 * (q:ℝ)^2 * Real.exp (-2*T*(entryTolerance q rho w - η)^2) :=
  LongIndelLengthProof.supplied_alignment_bound P hq hT R hR Q hQ x y hlaw c hc rho w hRho hW hFloor η hη E A hA ha

end LongIndelLengthChallenge
