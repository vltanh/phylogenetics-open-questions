module
public import PairedMetricRooting.Main
public section

namespace PairedMetricRootingChallenge
open MeasureTheory ProbabilityTheory Filter Finset
open scoped Classical

section
open PairedMetricRooting
theorem contrast_by_sister (height : Heights) (offset : Fin 3 → ℝ)
    (delta H u v : ℝ) (hv : H ≤ v)
    (h : ∀ s, H ≤ s → offset 0 - offset 1 + height 0 s - height 1 s = delta) :
    contrast height offset v v = delta ∧
    contrast height offset u v =
      delta - ((height 0 v - height 0 u) + (height 2 v - height 2 u)) ∧
    contrast height offset v u =
      delta + ((height 1 v - height 1 u) + (height 2 v - height 2 u)) :=
  PairedMetricRooting.contrast_by_sister height offset delta H u v hv h
end

section
open PairedMetricRooting
theorem rate_preimage_width (integrated : ℝ → ℝ) (r0 a b u v : ℝ)
    (hr0 : 0 < r0) (huv : u ≤ v)
    (hslope : ∀ x y, x ≤ y → 2 * r0 * (y - x) ≤ integrated y - integrated x)
    (ha : a ≤ integrated u) (hb : integrated v ≤ b) :
    v - u ≤ (b - a) / (2 * r0) :=
  PairedMetricRooting.rate_preimage_width integrated r0 a b u v hr0 huv hslope ha hb
end

section
open PairedMetricRooting
theorem paired_atom (mass residual : Set ℝ → ℝ) (p κ r0 η : ℝ)
    (hη : 0 ≤ η) (hres : ∀ a b, a ≤ b → 0 ≤ residual (Set.Icc a b))
    (hbound : IntervalBound residual (κ / (2 * r0)))
    (hmix : ∀ a b, a ≤ b →
      mass (Set.Icc a b) =
        (if a ≤ 0 ∧ 0 ≤ b then p ^ 2 else 0) + residual (Set.Icc a b)) :
    mass (Set.Icc 0 0) = p ^ 2 ∧
      mass (Set.Icc (-8 * η) (8 * η)) ≤ p ^ 2 + 8 * η * κ / r0 :=
  PairedMetricRooting.paired_atom mass residual p κ r0 η hη hres hbound hmix
end

section
open PairedMetricRooting
theorem gap_and_two_locus (t : ℝ) :
    mscTrue t ^ 2 - mscWrong t ^ 2 = gap t ∧
      1 - mscTrue t ^ 2 ≤ (4 / 3) * Real.exp (-t) :=
  PairedMetricRooting.gap_and_two_locus t
end

section
open PairedMetricRooting
theorem vote_certificate {K N : ℕ} (ideal observed : Fin K → Fin N → Fin 3 → ℝ) (η : ℝ)
    (v : Fin K → Fin N → Fin 3)
    (err : ∀ k i j, |observed k i j - ideal k i j| ≤ 4*η)
    (nearest : ∀ k i, |observed k i (v k i)| ≤ |observed k i 0|)
    (lose : ∃ j, j ≠ 0 ∧ voteTotal v 0 ≤ voteTotal v j) :
    (K:ℝ) * N / 2 ≤ ∑ k, ∑ i, failureFlag (ideal k i 0) (ideal k i 1) (ideal k i 2) η :=
  PairedMetricRooting.vote_certificate ideal observed η v err nearest lose
end

section
open PairedMetricRooting
theorem pooled_risk {Ω : Type*} [MeasurableSpace Ω] {N K : ℕ}
    (μ : Measure Ω) [IsProbabilityMeasure μ] (hN : 0 < N) (hK : 0 < K)
    (ideal observed : Ω → Fin K → Fin N → Fin 3 → ℝ) (η : ℝ)
    (X : Fin K → Fin N → Ω → ℝ)
    (spec : ∀ k i ω, X k i ω =
      failureFlag (ideal ω k i 0) (ideal ω k i 1) (ideal ω k i 2) η)
    (hm : ∀ k i, Measurable (X k i)) (hi : ∀ k, iIndepFun (X k) μ)
    (p : ℝ) (hp : ∀ k i, ∫ ω, X k i ω ∂μ ≤ p) (h : p < 1/2)
    (E : Set Ω) (v : Ω → Fin K → Fin N → Fin 3)
    (err : ∀ ω ∈ E, ∀ k i j, |observed ω k i j - ideal ω k i j| ≤ 4*η)
    (nearest : ∀ ω k i, |observed ω k i (v ω k i)| ≤ |observed ω k i 0|) :
    μ.real {ω | ∃ j, j ≠ 0 ∧ voteTotal (v ω) 0 ≤ voteTotal (v ω) j} ≤
      μ.real Eᶜ + Real.exp (-2 * (N:ℝ) * (1/2-p)^2) :=
  PairedMetricRooting.pooled_risk μ hN hK ideal observed η X spec hm hi p hp h E v err nearest
end

section
open PairedMetricRooting
theorem common_observation_risk (n m : ℕ) (length success₁ success₂ err₁ err₂ : ℝ)
    (hs₁ : success₁ ≤ 1) (hs₂ : success₂ ≤ 1) (hs : success₁ + success₂ ≤ 1)
    (he₁ : commonAtomMass n length ^ m * (1 - success₁) ≤ err₁)
    (he₂ : commonAtomMass n length ^ m * (1 - success₂) ≤ err₂) :
    commonAtomMass n length ^ m / 2 ≤ max err₁ err₂ :=
  PairedMetricRooting.common_observation_risk n m length success₁ success₂ err₁ err₂ hs₁ hs₂ hs he₁ he₂
end

section
open PairedMetricRooting
theorem three_root_prior (success reference : Fin 3 → ℝ) (ε : ℝ)
    (hchange : ∀ i, success i ≤ reference i + ε)
    (hreference : ∑ i : Fin 3, reference i ≤ 1) :
    (∑ i : Fin 3, success i) / 3 ≤ 1 / 3 + ε :=
  PairedMetricRooting.three_root_prior success reference ε hchange hreference
end

section
open PairedMetricRooting
theorem realize_species_substitution_length (r0 H duration M target : ℝ)
    (hr0 : 0 < r0) (hpositive : 0 < duration) (hduration : duration ≤ H)
    (hM : 2 * r0 * H ≤ M) (htarget : M / 2 ≤ target) :
    r0 ≤ target / duration ∧ duration * (target / duration) = target :=
  PairedMetricRooting.realize_species_substitution_length r0 H duration M target hr0 hpositive hduration hM htarget
end

section
open PairedMetricRooting
theorem nearest_one (a b c ha hb hc η : ℝ) (za : a = 0) (sb : 8*η < |b|)
    (sc : 8*η < |c|) (ea : |ha-a| ≤ 4*η) (eb : |hb-b| ≤ 4*η) (ec : |hc-c| ≤ 4*η) :
    |ha| < |hb| ∧ |ha| < |hc| :=
  PairedMetricRooting.nearest_one a b c ha hb hc η za sb sc ea eb ec
end

section
open PairedMetricRooting
theorem gap_mono {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) :
    0 ≤ gap s ∧ gap s ≤ gap t :=
  PairedMetricRooting.gap_mono hs hst
end

section
open PairedMetricRooting
theorem one_pair {Ω : Type*} [MeasurableSpace Ω] (μ : MeasureTheory.Measure Ω)
    [MeasureTheory.IsProbabilityMeasure μ] (A B C : Set Ω)
    (t slack : ℝ) (hA : mscTrue t ^ 2 ≤ μ.real A)
    (hB : μ.real (A ∩ B) ≤ slack) (hC : μ.real (A ∩ C) ≤ slack)
    (hMeas : MeasurableSet A) :
    μ.real (Aᶜ ∪ (A ∩ B) ∪ (A ∩ C)) ≤ 4/3 * Real.exp (-t) + 2*slack :=
  PairedMetricRooting.one_pair μ A B C t slack hA hB hC hMeas
end

section
open PairedMetricRooting
theorem pair_risk {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (A : Set Ω) (ha : MeasurableSet A)
    (x y z : Ω → ℝ) (t s slack : ℝ)
    (mass : μ.real A = mscTrue t ^ 2)
    (zero : ∀ ω ∈ A, x ω = y ω)
    (small : μ.real {ω | ω ∈ A ∧ |z ω - y ω| ≤ slack} ≤ μ.real A * s) :
    μ.real {ω | ¬ (ω ∈ A ∧ x ω = y ω ∧ slack < |z ω - y ω| ∧ slack < |z ω - x ω|)} ≤
      1 - mscTrue t ^ 2 * (1-s) :=
  PairedMetricRooting.pair_risk μ A ha x y z t s slack mass zero small
end

section
open PairedMetricRooting
theorem matching_vote {Ω : Type*} [MeasurableSpace Ω] {N K : ℕ}
    (μ : Measure Ω) [IsProbabilityMeasure μ] (hN : 0 < N) (hK : 0 < K)
    (X : Fin K → Fin N → Ω → ℝ) (hm : ∀ k i, Measurable (X k i))
    (hi : ∀ k, iIndepFun (X k) μ)
    (hb : ∀ k i ω, X k i ω ∈ Set.Icc (0:ℝ) 1)
    (p : ℝ) (hp : ∀ k i, ∫ ω, X k i ω ∂μ ≤ p) (h : p < 1/2) :
    μ.real {ω | (K:ℝ)*N / 2 ≤ ∑ k, ∑ i, X k i ω} ≤
      Real.exp (-2 * (N:ℝ) * (1/2-p)^2) :=
  PairedMetricRooting.matching_vote μ hN hK X hm hi hb p hp h
end

section
open PairedMetricRooting
theorem paired_product (μ ν : Measure ℝ) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (δ p C : ℝ) (hC : 0 ≤ C)
    (aμ : μ.real {δ} = p) (aν : ν.real {δ} = p)
    (bμ : ∀ a b : ℝ, a ≤ b → μ.real (Set.Icc a b \ {δ}) ≤ C * (b-a))
    (bν : ∀ a b : ℝ, a ≤ b → ν.real (Set.Icc a b \ {δ}) ≤ C * (b-a)) :
    (μ.prod ν).real {z : ℝ × ℝ | z.1 - z.2 = 0} = p^2 ∧
    ∀ a b : ℝ, a ≤ b →
      (μ.prod ν).real {z : ℝ × ℝ | z.1 - z.2 ∈ Set.Icc a b} ≤
        (if a ≤ 0 ∧ 0 ≤ b then p^2 else 0) + (1+p) * C * (b-a) :=
  PairedMetricRooting.paired_product μ ν δ p C hC aμ aν bμ bν
end

section
open PairedMetricRooting
theorem triplet_risk {Ω : Type*} [MeasurableSpace Ω] {N : ℕ}
    (μ : Measure Ω) [IsProbabilityMeasure μ] (hN : 0 < N)
    (X : Fin 3 → Fin N → Ω → ℝ) (hm : ∀ k i, Measurable (X k i))
    (hi : ∀ k, iIndepFun (X k) μ)
    (hb : ∀ k i ω, X k i ω ∈ Set.Icc (0:ℝ) 1)
    (p q d : ℝ) (hp : ∀ i, p ≤ ∫ ω, X 0 i ω ∂μ)
    (hq : ∀ k, k ≠ 0 → ∀ i, ∫ ω, X k i ω ∂μ ≤ q)
    (hd : 0 < d) (gap_bound : d ≤ p-q)
    (score : Fin 3 → Ω → ℝ) (E : Set Ω)
    (low : ∀ ω ∈ E, ∑ i, X 0 i ω ≤ score 0 ω)
    (high : ∀ ω ∈ E, ∀ k, k ≠ 0 → score k ω ≤ ∑ i, X k i ω) :
    μ.real {ω | ∃ k, k ≠ 0 ∧ score 0 ω ≤ score k ω} ≤
      μ.real Eᶜ + 3 * Real.exp (-(N:ℝ) * d^2 / 2) :=
  PairedMetricRooting.triplet_risk μ hN X hm hi hb p q d hp hq hd gap_bound score E low high
end

section
open PairedMetricRooting
theorem uniform_risk {k : ℕ} (hk : 0 < k) (mass : ℝ) (hm : 0 ≤ mass)
    (success err : Fin k → ℝ) (hs : ∑ i, success i ≤ 1)
    (he : ∀ i, mass * (1-success i) ≤ err i) :
    ∃ i, mass * (1 - 1/(k:ℝ)) ≤ err i :=
  PairedMetricRooting.uniform_risk hk mass hm success err hs he
end

section
open PairedMetricRooting
theorem path_length {Q : ℕ} (sizes : ℕ → ℕ) (start : sizes 0 ≤ 2^Q)
    (step : ∀ i, i < Q → sizes (i+1) ≤ (sizes i + 1)/2) : sizes Q ≤ 1 :=
  PairedMetricRooting.path_length sizes start step
end

section
open PairedMetricRooting
theorem path_risk {Ω : Type*} [MeasurableSpace Ω] {Q : ℕ}
    (μ : Measure Ω) [IsProbabilityMeasure μ] (E failure : Set Ω)
    (bad : Fin Q → Set Ω) (tail : ℝ)
    (risk : ∀ i, μ.real (bad i) ≤ tail)
    (path : ∀ ω ∈ E, (∀ i, ω ∉ bad i) → ω ∉ failure) :
    μ.real failure ≤ μ.real Eᶜ + Q*tail :=
  PairedMetricRooting.path_risk μ E failure bad tail risk path
end

section
open PairedMetricRooting
theorem upper_frequency {Ω : Type*} [MeasurableSpace Ω] {N : ℕ} (μ : Measure Ω)
    [IsProbabilityMeasure μ] (hN : 0 < N)
    (X : Fin N → Ω → ℝ) (hm : ∀ i, Measurable (X i)) (hi : iIndepFun X μ)
    (hb : ∀ i ω, X i ω ∈ Set.Icc (0:ℝ) 1) (p d : ℝ)
    (hp : ∀ i, ∫ ω, X i ω ∂μ ≤ p) (hd : 0 ≤ d) :
    μ.real {ω | (N:ℝ) * (p + d/2) ≤ ∑ i, X i ω} ≤
      Real.exp (-(N:ℝ) * d^2 / 2) :=
  PairedMetricRooting.upper_frequency μ hN X hm hi hb p d hp hd
end

section
open PairedMetricRooting
theorem lower_frequency {Ω : Type*} [MeasurableSpace Ω] {N : ℕ} (μ : Measure Ω)
    [IsProbabilityMeasure μ] (hN : 0 < N)
    (X : Fin N → Ω → ℝ) (hm : ∀ i, Measurable (X i)) (hi : iIndepFun X μ)
    (hb : ∀ i ω, X i ω ∈ Set.Icc (0:ℝ) 1) (p d : ℝ)
    (hp : ∀ i, p ≤ ∫ ω, X i ω ∂μ) (hd : 0 ≤ d) :
    μ.real {ω | ∑ i, X i ω ≤ (N:ℝ) * (p - d/2)} ≤
      Real.exp (-(N:ℝ) * d^2 / 2) :=
  PairedMetricRooting.lower_frequency μ hN X hm hi hb p d hp hd
end

section
open PairedMetricRooting
theorem error_sandwich (d01 d02 d11 d12 h01 h02 h11 h12 η : ℝ)
    (h1 : |h01 - d01| ≤ η) (h2 : |h02 - d02| ≤ η)
    (h3 : |h11 - d11| ≤ η) (h4 : |h12 - d12| ≤ η) :
    ((d01 - d02) - (d11 - d12) = 0 →
      |(h01 - h02) - (h11 - h12)| ≤ 4 * η) ∧
    (|(h01 - h02) - (h11 - h12)| ≤ 4 * η →
      |(d01 - d02) - (d11 - d12)| ≤ 8 * η) :=
  PairedMetricRooting.error_sandwich d01 d02 d11 d12 h01 h02 h11 h12 η h1 h2 h3 h4
end

section
open PairedMetricRooting
theorem strict_triplet_ranking (correct lower rival upper p q slack : ℝ)
    (hcorrect : lower ≤ correct) (hrival : rival ≤ upper)
    (hlower : p - (p - q - slack) / 2 < lower)
    (hupper : upper < q + slack + (p - q - slack) / 2) :
    rival < correct :=
  PairedMetricRooting.strict_triplet_ranking correct lower rival upper p q slack hcorrect hrival hlower hupper
end

section
open PairedMetricRooting
theorem halving_step (budget size next : ℕ) (hsize : size ≤ 2 ^ (budget + 1))
    (hnext : next ≤ (size + 1) / 2) :
    next ≤ 2 ^ budget :=
  PairedMetricRooting.halving_step budget size next hsize hnext
end

section
open PairedMetricRooting
theorem jc_distance_error (D η observed expected : ℝ)
    (hD : 0 ≤ D) (hη : 0 ≤ η)
    (hleft : Real.exp (-(4 / 3) * D) / 2 ≤ observed)
    (hright : Real.exp (-(4 / 3) * D) ≤ expected)
    (herr : |observed - expected| ≤ (2 / 3) * η * Real.exp (-(4 / 3) * D)) :
    |correctedDistance observed - correctedDistance expected| ≤ η :=
  PairedMetricRooting.jc_distance_error D η observed expected hD hη hleft hright herr
end

end PairedMetricRootingChallenge
