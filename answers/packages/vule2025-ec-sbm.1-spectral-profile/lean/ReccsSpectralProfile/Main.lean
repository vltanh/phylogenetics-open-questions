module

public import ReccsSpectralProfile.Defs

@[expose] public section

open MeasureTheory Filter
open scoped BigOperators

namespace ReccsSpectralProfile

/-- Proposition 2, the exact torus graphs share the required input data. -/
theorem torus_profiles (m : Nat) (hm : 7 ≤ m) (hOdd : Odd m) :
    profileMatches (slowTorus m) (fasterTorus m) Prod.snd ∧
    blockDegreesMatch (slowTorus m) (fasterTorus m) Prod.snd ∧
    matchingAcrossBlocks (slowTorus m) (fasterTorus m) ∧
    simple (slowTorus m) ∧ simple (fasterTorus m) ∧
    connected (slowTorus m) ∧ connected (fasterTorus m) ∧
    triangleFree (slowTorus m) ∧ triangleFree (fasterTorus m) ∧
    ¬ bipartite (slowTorus m) ∧ ¬ bipartite (fasterTorus m) ∧
    (∀ v, degree (slowTorus m) v = 5 ∧ degree (fasterTorus m) v = 5) ∧
    ∀ b, cutMinimum (slowTorus m) (blockVertices Prod.snd b) 4 := by
  sorry

/-- Proposition 2, the normalized gap of each graph is a cycle gap divided by five. -/
theorem torus_gaps (m : Nat) (hm : 7 ≤ m) (hOdd : Odd m) :
    gap (slowTorus m) = cycleGap (m * m) / 5 ∧
    gap (fasterTorus m) = cycleGap (5 * m) / 5 := by
  sorry

/-- Proposition 2, the ratio is asymptotic to m squared divided by 25. -/
theorem torus_time_ratio :
    Tendsto (fun k : Nat =>
      let m := 2 * k + 7
      characteristicTime (gap (slowTorus m)) / characteristicTime (gap (fasterTorus m)) /
        ((m : ℝ) ^ 2 / 25)) atTop (nhds 1) := by
  sorry

/-- Theorem 3, sharp-scale pairs on an unbounded sequence of sizes.
The construction uses a bipartite Ramanujan graph. -/
theorem sharp_profile_separation :
    ∃ lo hi : ℝ, 0 < lo ∧ 0 < hi ∧ ∀ cutoff : Nat,
      ∃ n : Nat, cutoff < n ∧
      ∃ slow fast : Adjacency (Fin n × Bool),
        simple slow ∧ simple fast ∧ connected slow ∧ connected fast ∧
        ¬ bipartite slow ∧ ¬ bipartite fast ∧ triangleFree slow ∧ triangleFree fast ∧
        (∀ v, degree slow v = 9 ∧ degree fast v = 9) ∧
        profileMatches slow fast Prod.snd ∧ blockDegreesMatch slow fast Prod.snd ∧
        matchingAcrossBlocks slow fast ∧
        (∀ b, cutMinimum slow (blockVertices Prod.snd b) 8) ∧
        0 < gap slow ∧ gap slow < 1 ∧ 0 < gap fast ∧ gap fast < 1 ∧
        lo * ((2 * n : Nat) : ℝ) ^ 2 ≤ characteristicTime (gap slow) / characteristicTime (gap fast) ∧
        characteristicTime (gap slow) / characteristicTime (gap fast) ≤ hi * ((2 * n : Nat) : ℝ) ^ 2 := by
  sorry

/-- Theorem 3, the upper and lower absolute time bounds at a fixed regular degree. -/
theorem fixed_degree_time_bounds {V : Type*} [Fintype V] [DecidableEq V]
    (graph : Adjacency V) (d : Nat) (hRegular : ∀ v, degree graph v = d)
    (hDegree : 2 ≤ d) (hSize : 2 * (1 + d ^ 2) < Fintype.card V)
    (hSimple : simple graph) (hConnected : connected graph) :
    0 < gap graph ∧ gap graph < 1 ∧
    1 / Real.log (d : ℝ) ≤ characteristicTime (gap graph) ∧
    characteristicTime (gap graph) ≤ (d : ℝ) * ((Fintype.card V : ℝ) - 1) ^ 2 / 2 := by
  sorry

/-- Proposition 4, additive error when both inputs induce the same predictor law. -/
theorem common_law_absolute_error {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (predict : Ω → ℝ)
    (low high : ℝ) (_hOrder : low < high)
    (hLow : Integrable (fun ω => |predict ω - low|) P)
    (hHigh : Integrable (fun ω => |predict ω - high|) P) :
    (high - low) / 2 ≤
      max (∫ ω, |predict ω - low| ∂P) (∫ ω, |predict ω - high| ∂P) := by
  have point (x : Ω) : high - low ≤ |predict x - low| + |predict x - high| := by
    linarith [le_abs_self (predict x - low), neg_le_abs (predict x - high)]
  have h := integral_mono (μ := P) (integrable_const (high - low)) (hLow.add hHigh) point
  simp only [Pi.add_apply] at h
  rw [integral_add hLow hHigh, integral_const] at h
  simp only [probReal_univ,one_smul] at h
  exact div_le_iff₀ (by norm_num : (0:ℝ) < 2) |>.mpr (by
    linarith [le_max_left (∫ ω, |predict ω - low| ∂P) (∫ ω, |predict ω - high| ∂P),
      le_max_right (∫ ω, |predict ω - low| ∂P) (∫ ω, |predict ω - high| ∂P)])

/-- Proposition 4, disjoint success intervals for a common predictor law. -/
theorem common_law_multiplicative_error {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (predict : Ω → ℝ)
    (hMeasurable : Measurable predict) (low high factor : ℝ)
    (hLow : 0 < low) (_hOrder : low < high) (hFactor : 1 ≤ factor)
    (hSeparated : factor ^ 2 < high / low) :
    min (P.real (predict ⁻¹' Set.Icc (low / factor) (factor * low)))
        (P.real (predict ⁻¹' Set.Icc (high / factor) (factor * high))) ≤ 1 / 2 := by
  let A := predict ⁻¹' Set.Icc (low / factor) (factor * low)
  let B := predict ⁻¹' Set.Icc (high / factor) (factor * high)
  have sep : factor * low < high / factor := by
    rw [lt_div_iff₀ (by linarith : 0 < factor)]
    nlinarith [(lt_div_iff₀ hLow).mp hSeparated]
  have disj : Disjoint A B := Set.disjoint_left.mpr fun _ hx hy =>
    (not_lt.mpr (le_trans hy.1 hx.2)) sep
  have h : P.real A + P.real B ≤ 1 := by
    rw [←measureReal_union disj (hMeasurable measurableSet_Icc)]
    simp
  change min (P.real A) (P.real B) ≤ _
  rcases le_total (P.real A) (P.real B) with e|e
  · rw [min_eq_left e]
    linarith
  · rw [min_eq_right e]
    linarith

/-- Proposition 5, evaluating each minimum at the other minimizer. -/
theorem rayleigh_sandwich {Vector : Type*} (formG formH : Vector → ℝ)
    (centered : Set Vector) {modeG modeH : Vector}
    (hModeG : modeG ∈ centered) (hModeH : modeH ∈ centered)
    (hMinG : ∀ f ∈ centered, formG modeG ≤ formG f)
    (hMinH : ∀ f ∈ centered, formH modeH ≤ formH f) :
    formH modeH - formG modeH ≤ formH modeH - formG modeG ∧
      formH modeH - formG modeG ≤ formH modeG - formG modeG := by
  exact ⟨sub_le_sub_left (hMinG _ hModeH) _, sub_le_sub_right (hMinH _ hModeG) _⟩

/-- Proposition 5, stability from relative form comparisons. -/
theorem relative_form_stability {Vector : Type*} (formG formH : Vector → ℝ)
    (centered : Set Vector) {modeG modeH : Vector} (epsilon : ℝ)
    (hEps : 0 ≤ epsilon ∧ epsilon < 1)
    (hModeG : modeG ∈ centered) (hModeH : modeH ∈ centered)
    (hMinG : ∀ f ∈ centered, formG modeG ≤ formG f)
    (hMinH : ∀ f ∈ centered, formH modeH ≤ formH f)
    (hRelative : ∀ f ∈ centered,
      (1 - epsilon) * formG f ≤ formH f ∧ formH f ≤ (1 + epsilon) * formG f) :
    (1 - epsilon) * formG modeG ≤ formH modeH ∧
      formH modeH ≤ (1 + epsilon) * formG modeG := by
  exact ⟨(mul_le_mul_of_nonneg_left (hMinG _ hModeH)
    (sub_nonneg.mpr hEps.2.le)).trans (hRelative _ hModeH).1,
    (hMinH _ hModeG).trans (hRelative _ hModeG).2⟩

/-- A constant midpoint attains the common-law absolute error lower bound. -/
theorem midpoint_attains {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (low high : ℝ) (h : low < high) :
    max (∫ _ : Ω, |(low + high) / 2 - low| ∂P)
        (∫ _ : Ω, |(low + high) / 2 - high| ∂P) = (high - low) / 2 := by
  rw [abs_of_nonneg (by linarith : 0 ≤ (low + high) / 2 - low),
    abs_of_nonpos (by linarith : (low + high) / 2 - high ≤ 0)]
  simp only [integral_const,probReal_univ,one_smul]
  rw [show (low + high)/2 - low = (high - low)/2 by ring,
    show -((low + high)/2 - high) = (high - low)/2 by ring, max_self]

/-- The multiplicative threshold is inclusive. At and above it a single
prediction belongs to both success intervals. -/
theorem common_prediction_iff (low high factor : ℝ)
    (hLow : 0 < low) (hOrder : low < high) (hFactor : 1 ≤ factor) :
    (∃ z, z ∈ Set.Icc (low / factor) (factor * low) ∧
      z ∈ Set.Icc (high / factor) (factor * high)) ↔ high / low ≤ factor ^ 2 := by
  have hf : 0 < factor := by linarith
  rw [div_le_iff₀ hLow]
  constructor
  · rintro ⟨z,⟨_,e⟩,⟨e',_⟩⟩
    nlinarith [(div_le_iff₀ hf).mp (e'.trans e)]
  · intro e
    have b : high / factor ≤ factor * low := (div_le_iff₀ hf).mpr (by nlinarith)
    exact ⟨factor * low, ⟨(div_le_div_of_nonneg_right hOrder.le hf.le).trans b,le_rfl⟩,
      ⟨b,mul_le_mul_of_nonneg_left hOrder.le hf.le⟩⟩

/-- For a common output law, some member of a finite family of disjoint
success intervals has success probability at most the reciprocal family size. -/
theorem packing_bound {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (predict : Ω → ℝ) (meas : Measurable predict)
    {n : ℕ} (hn : 0 < n) (t : Fin n → ℝ) (c : ℝ)
    (sep : ∀ i j, i < j → c * t i < t j / c) :
    ∃ i, P.real (predict ⁻¹' Set.Icc (t i / c) (c * t i)) ≤ 1 / (n : ℝ) := by
  let E := fun i => predict ⁻¹' Set.Icc (t i / c) (c * t i)
  have ord (i j) (h : i < j) : Disjoint (E i) (E j) :=
    Set.disjoint_left.mpr fun _ x y => (not_lt.mpr (le_trans y.1 x.2)) (sep i j h)
  have s : ∑ i, P.real (E i) ≤ 1 := by
    have hd : Pairwise (fun i j => Disjoint (E i) (E j)) := by
      intro i j hij
      rcases lt_or_gt_of_ne hij with h|h
      · exact ord i j h
      · exact (ord j i h).symm
    rw [←measureReal_iUnion_fintype (f := E) hd (fun _ => meas measurableSet_Icc)]
    simp
  by_contra! bad
  have : NeZero n := ⟨hn.ne'⟩
  have h : (∑ _ : Fin n, 1 / (n : ℝ)) < ∑ i, P.real (E i) :=
    Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty (fun i _ => bad i)
  have hn' : (n : ℝ) ≠ 0 := by positivity
  simp [hn'] at h
  exact not_lt.mpr s h

end ReccsSpectralProfile
