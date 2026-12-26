module
public import DecodingAttribution.Results
public section

namespace DecodingAttributionChallenge
open DecodingAttribution
open scoped BigOperators Topology
open Filter MeasureTheory ProbabilityTheory Finset

section
open DecodingAttribution
theorem toyPaths (A : Alignment 4) :
    Feasible toyLengths toyDraws A ↔
      A ∈ toyDecode :: [anchor,x₁ ∪ y₁,x₂ ∪ y₂] :: toyDraws :=
  DecodingAttribution.toyPaths A
end

section
open DecodingAttribution
theorem toyPosterior :
    ∀ A ∈ toyDraws, Valid toyLengths A ∧ A.length = 4 ∧ (pairs A).card = 7 :=
  DecodingAttribution.toyPosterior
end

section
open DecodingAttribution
theorem toyScoreGap :
    weightedScore toyDraws toyDecode = 24 ∧
    (∀ D ∈ toyDraws, weightedScore toyDraws D = 22) ∧
    weightedScore toyDraws [anchor,x₁ ∪ y₁,x₂ ∪ y₂] = 20 ∧
    ∀ B : Alignment 4, Feasible toyLengths toyDraws B → B ≠ toyDecode →
      weightedScore toyDraws B ≤ 22 :=
  DecodingAttribution.toyScoreGap
end

section
open DecodingAttribution
theorem toyUnique (A : Alignment 4) :
    Maximizes toyLengths toyDraws A ↔ A = toyDecode :=
  DecodingAttribution.toyUnique A
end

section
open DecodingAttribution
theorem toyMaximizer :
    Maximizes toyLengths toyDraws toyDecode ∧
    ∀ B : Alignment 4, Maximizes toyLengths toyDraws B →
      B.length = 5 ∧ pairs B = pairs [anchor] ∧
      ∀ R ∈ toyDraws, expansion B R = 5/4 ∧ precision B R = 1 ∧ «recall» B R = 6/7 :=
  DecodingAttribution.toyMaximizer
end

section
open DecodingAttribution
theorem toyDrawMetrics :
    ∀ R ∈ toyDraws,
      mean (toyDraws.map fun D => expansion D R) = 1 ∧
      mean (toyDraws.map fun D => precision D R) = 25/28 ∧
      mean (toyDraws.map fun D => «recall» D R) = 25/28 ∧
      mean (toyDraws.map fun D => «recall» D R) - «recall» toyDecode R = 1/28 ∧
      expansion toyDecode R - mean (toyDraws.map fun D => expansion D R) = 1/4 :=
  DecodingAttribution.toyDrawMetrics
end

section
open DecodingAttribution
theorem toyDegenerate (R : Alignment 4) (hR : R ∈ toyDraws) (A : Alignment 4) :
    Feasible toyLengths [R,R,R,R] A ↔ A = R :=
  DecodingAttribution.toyDegenerate R hR A
end

section
open DecodingAttribution
theorem total_width {m : ℕ} (lengths : Counts m) (A : Alignment m) (hA : Valid lengths A) :
    (A.map Finset.card).sum = ∑ i, lengths i :=
  DecodingAttribution.total_width lengths A hA
end

section
open DecodingAttribution
theorem starts_anchor {m : ℕ} (lengths : Counts m) (draws : List (Alignment m)) (H : Column m)
    (B : Alignment m) (h : Feasible lengths draws B)
    (init : ∀ A ∈ draws, ∃ T, A = H :: T ∧ H ∉ T) (hn : H.Nonempty)
    (hp : ∃ i, 0 < lengths i) :
    ∃ T, B = H :: T ∧ H ∉ T ∧ ∀ C ∈ T, ∃ D ∈ draws, C ∈ D :=
  DecodingAttribution.starts_anchor lengths draws H B h init hn hp
end

section
open DecodingAttribution
theorem singleton_optimum {m : ℕ} (lengths : Counts m) (draws : List (Alignment m))
    (H : Column m) (candidate : Alignment m)
    (init : ∀ A ∈ draws, ∃ T, A = H :: T ∧ H ∉ T)
    (hn : H.Nonempty) (hp : ∃ i, 0 < lengths i)
    (freq : ∀ A ∈ draws, ∀ C ∈ A, C ≠ H →
      (draws.filter fun D => decide (C ∈ D)).length = if C.card = 1 then 2 else 1)
    (fit : Feasible lengths draws candidate)
    (value : weightedScore draws candidate = H.card * draws.length + 2*((∑ i, lengths i) - H.card)) :
    Maximizes lengths draws candidate ∧
      ∀ B, Maximizes lengths draws B →
        B.length = 1 + ((∑ i, lengths i) - H.card) ∧ pairs B = pairs [H] :=
  DecodingAttribution.singleton_optimum lengths draws H candidate init hn hp freq fit value
end

section
open DecodingAttribution
theorem windowFrequency :
    ∀ A ∈ windowDraws 25, ∀ C ∈ A, C ≠ windowAnchor 25 →
      ((windowDraws 25).filter fun D => decide (C ∈ D)).length =
        if C.card = 1 then 2 else 1 :=
  DecodingAttribution.windowFrequency
end

section
open DecodingAttribution
theorem windowScore :
    weightedScore (windowDraws 25) (windowDecode 25) = 98 :=
  DecodingAttribution.windowScore
end

section
open DecodingAttribution
theorem windowAnchored :
    ∀ A ∈ windowDraws 25, ∃ T, A = windowAnchor 25 :: T ∧ windowAnchor 25 ∉ T :=
  DecodingAttribution.windowAnchored
end

section
open DecodingAttribution
theorem windowValid :
    ∀ A ∈ windowDecode 25 :: windowDraws 25, Valid (windowLengths 25) A :=
  DecodingAttribution.windowValid
end

section
open DecodingAttribution
theorem windowFeasible :
    Feasible (windowLengths 25) (windowDraws 25) (windowDecode 25) :=
  DecodingAttribution.windowFeasible
end

section
open DecodingAttribution
theorem windowMetrics :
    (pairs [windowAnchor 25]).card = 1 ∧
      ∀ A ∈ windowDraws 25, pairs [windowAnchor 25] ⊆ pairs A ∧
        122 ≤ (pairs A).card ∧ A.length ≤ 5 :=
  DecodingAttribution.windowMetrics
end

section
open DecodingAttribution
theorem windowDecodeStats :
    (windowDraws 25).length = 24 ∧ (windowDecode 25).length = 26 ∧
      pairs (windowDecode 25) = pairs [windowAnchor 25] :=
  DecodingAttribution.windowDecodeStats
end

section
open DecodingAttribution
theorem windowEffect :
    ∀ R ∈ windowDraws 25, 26/5 ≤ expansion (windowDecode 25) R ∧
      precision (windowDecode 25) R = 1 ∧ «recall» (windowDecode 25) R ≤ 1/122 :=
  DecodingAttribution.windowEffect
end

section
open DecodingAttribution
theorem windowMaximizer :
    Maximizes (windowLengths 25) (windowDraws 25) (windowDecode 25) ∧
      ∀ B : Alignment 25, Maximizes (windowLengths 25) (windowDraws 25) B →
        weightedScore (windowDraws 25) B = 98 ∧ B.length = 26 ∧
        pairs B = pairs [windowAnchor 25] ∧
        ∀ R ∈ windowDraws 25, 26/5 ≤ expansion B R ∧
          precision B R = 1 ∧ «recall» B R ≤ 1/122 :=
  DecodingAttribution.windowMaximizer
end

section
open DecodingAttribution
theorem star_singleton_count (n i : ℕ) (hn : 4 ≤ n) (hi : 1 ≤ i) (hi' : i ≤ n) :
    ((Ico 1 n).filter fun j =>
      j = i ∨ j + 1 = i ∨ (i = 1 ∧ j = 2) ∨ (i = n ∧ j + 2 = n)).card = 2 :=
  DecodingAttribution.star_singleton_count n i hn hi hi'
end

section
open DecodingAttribution
theorem star_interval_count (n l r : ℕ) (hlr : l < r) :
    ((Ico 1 n).filter fun j => (l = 1 ∧ j = r + 1) ∨ (r = n ∧ j + 2 = l)).card =
      if (l = 1 ∧ r + 1 < n) ∨ (r = n ∧ 3 ≤ l) then 1 else 0 :=
  DecodingAttribution.star_interval_count n l r hlr
end

section
open DecodingAttribution
theorem star_severity (n j : ℕ) (hn : 4 ≤ n) (hj : 1 ≤ j) (hj' : j < n) :
    let k := 1 + (j - 1).choose 2 + (n - j - 1).choose 2
    let d : ℕ := 3 + (if 1 < j then 1 else 0) + (if j + 1 < n then 1 else 0)
    4 ≤ d ∧ d ≤ 5 ∧ 4 + (n - 2) * (n - 4) ≤ 4 * k ∧
      ((n : ℚ) + 1) / 5 ≤ ((n : ℚ) + 1) / d ∧
      (1 : ℚ) / k ≤ 4 / (4 + ((n - 2 : ℕ) : ℚ) * (n - 4 : ℕ)) :=
  DecodingAttribution.star_severity n j hn hj hj'
end

section
open DecodingAttribution
theorem star_limits :
    Tendsto (fun n : ℕ => ((n : ℚ) + 1) / 5) atTop atTop ∧
      Tendsto (fun n : ℕ => (4 : ℚ) / (4 + ((n - 2 : ℕ) : ℚ) * (n - 4 : ℕ)))
        atTop (𝓝 0) :=
  DecodingAttribution.star_limits
end

section
open DecodingAttribution
theorem refinement_valid {m : ℕ} (lengths : Counts m) (R : Alignment m) (hR : Valid lengths R)
    (parts : Column m → Alignment m)
    (sub : ∀ C ∈ R, ∀ D ∈ parts C, D.Nonempty ∧ D ⊆ C)
    (one : ∀ C ∈ R, ∀ p ∈ C, ((parts C).filter fun D => decide (p ∈ D)).length = 1) :
    Valid lengths (R.flatMap parts) :=
  DecodingAttribution.refinement_valid lengths R hR parts sub one
end

section
open DecodingAttribution
theorem common_alignment {m : ℕ} (lengths : Counts m) (B R : Alignment m)
    (hB : Valid lengths B) (hR : Valid lengths R) :
    Valid lengths (overlapAlignment B R) ∧
      pairs (overlapAlignment B R) = pairs B ∩ pairs R :=
  DecodingAttribution.common_alignment lengths B R hB hR
end

section
open DecodingAttribution
theorem refinement_iff {m : ℕ} (lengths : Counts m) (R : Alignment m) (hR : Valid lengths R)
    (P : Finset (Homology m)) :
    (P ⊆ pairs R ∧ ∃ A : Alignment m, Valid lengths A ∧ pairs A = P) ↔
    ∃ parts : Column m → Alignment m,
      (∀ C ∈ R, ∀ D ∈ parts C, D.Nonempty ∧ D ⊆ C) ∧
      (∀ C ∈ R, ∀ p ∈ C, ((parts C).filter fun D => decide (p ∈ D)).length = 1) ∧
      pairs (R.flatMap parts) = P :=
  DecodingAttribution.refinement_iff lengths R hR P
end

section
open DecodingAttribution
theorem attributionCorners {m : ℕ} (lengths : Counts m) (B R : Alignment m)
    (hB : Valid lengths B) (hR : Valid lengths R)
    (hM : (misses B R).Nonempty) :
    let M := (misses B R).card
    ∀ triple ∈ ([(M, 0, 0), (0, M, 0), (0, 0, M)] : List (ℕ × ℕ × ℕ)),
      ∃ S E : Alignment m, Valid lengths S ∧ Valid lengths E ∧
        pairs B ∩ pairs R ⊆ pairs E ∧ pairs E ⊆ pairs S ∧ pairs S ⊆ pairs R ∧
        attribution B R S E = triple :=
  DecodingAttribution.attributionCorners lengths B R hB hR hM
end

section
open DecodingAttribution
theorem attribution_total {m : ℕ} (B R S E : Alignment m) :
    let t := attribution B R S E
    t.1 + t.2.1 + t.2.2 = (misses B R).card :=
  DecodingAttribution.attribution_total B R S E
end

section
open DecodingAttribution
theorem attribution_simplex {m : ℕ} (lengths : Counts m) (B R : Alignment m)
    (hB : Valid lengths B) (hR : Valid lengths R) (hm : (misses B R).Nonempty)
    (x y z : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) (total : x+y+z = 1) :
    let M := (misses B R).card
    ∃ (p : Fin 3 → ℝ) (S E : Fin 3 → Alignment m),
      (∀ i, 0 ≤ p i) ∧ (∑ i, p i) = 1 ∧
      (∀ i, Valid lengths (S i) ∧ Valid lengths (E i) ∧
        pairs B ∩ pairs R ⊆ pairs (E i) ∧ pairs (E i) ⊆ pairs (S i) ∧ pairs (S i) ⊆ pairs R) ∧
      (∑ i, p i * (attribution B R (S i) (E i)).1) / M = x ∧
      (∑ i, p i * (attribution B R (S i) (E i)).2.1) / M = y ∧
      (∑ i, p i * (attribution B R (S i) (E i)).2.2) / M = z :=
  DecodingAttribution.attribution_simplex lengths B R hB hR hm x y z hx hy hz total
end

section
open DecodingAttribution
theorem paired_omissions {m : ℕ} (B A R : Alignment m) :
    (misses B R).card = (misses B R ∩ misses A R).card + (misses B R ∩ pairs A).card ∧
    «recall» A R - «recall» B R =
      (((misses B R ∩ pairs A).card : ℚ) - (misses A R ∩ pairs B).card) / (pairs R).card :=
  DecodingAttribution.paired_omissions B A R
end

section
open DecodingAttribution
theorem recall_mean_frequency {m : ℕ} (draws : List (Alignment m)) (R : Alignment m)
    (hDraws : draws ≠ []) (hR : (pairs R).Nonempty) :
    mean (draws.map fun A => «recall» A R) =
      (∑ e ∈ pairs R, pairFrequency draws e) / (pairs R).card :=
  DecodingAttribution.recall_mean_frequency draws R hDraws hR
end

section
open DecodingAttribution
theorem same_draw_decomposition {m : ℕ} (draws : List (Alignment m)) (B R : Alignment m)
    (hDraws : draws ≠ []) (hR : (pairs R).Nonempty) (hColumns : R ≠ []) :
    (1 - «recall» B R =
      (1 - mean (draws.map fun A => «recall» A R)) +
        (mean (draws.map fun A => «recall» A R) - «recall» B R)) ∧
    (expansion B R - 1 =
      (mean (draws.map fun A => (A.length : ℚ)) / R.length - 1) +
        ((B.length : ℚ) - mean (draws.map fun A => (A.length : ℚ))) / R.length) :=
  DecodingAttribution.same_draw_decomposition draws B R hDraws hR hColumns
end

section
open DecodingAttribution
theorem signed_recall {m : ℕ} (draws : List (Alignment m)) (B R : Alignment m)
    (hDraws : draws ≠ []) (hR : (pairs R).Nonempty) :
    mean (draws.map fun A => «recall» A R) - «recall» B R =
      ((∑ e ∈ misses B R, pairFrequency draws e) -
        ∑ e ∈ pairs R ∩ pairs B, (1 - pairFrequency draws e)) / (pairs R).card :=
  DecodingAttribution.signed_recall draws B R hDraws hR
end

section
open DecodingAttribution
theorem gap_swap {m : ℕ} (A R : Alignment m) :
    precision A R - «recall» A R = -(precision R A - «recall» R A) :=
  DecodingAttribution.gap_swap A R
end

section
open DecodingAttribution
theorem gap_bounds {m : ℕ} (A R : Alignment m) :
    -1 ≤ precision A R - «recall» A R ∧ precision A R - «recall» A R ≤ 1 :=
  DecodingAttribution.gap_bounds A R
end

section
open DecodingAttribution
theorem gap_exchange {ι : Type} [Fintype ι] {m : ℕ} (A : ι → Alignment m)
    (mass : ι → ι → ℝ) (symm : ∀ i j, mass i j = mass j i) :
    ∑ i, ∑ j, mass i j * ((precision (A i) (A j) - «recall» (A i) (A j) : ℚ) : ℝ) = 0 :=
  DecodingAttribution.gap_exchange A mass symm
end

section
open DecodingAttribution
theorem gap_tail {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {n : ℕ} (hn : 0 < n) (X : Fin n → Ω → ℝ)
    (indep : iIndepFun X μ) (meas : ∀ i, AEMeasurable (X i) μ)
    (bounded : ∀ i, ∀ᵐ ω ∂μ, X i ω ∈ Set.Icc (-1) 1)
    (center : ∀ i, ∫ ω, X i ω ∂μ = 0)
    (report : Ω → ℝ) (d b : ℝ) (hdb : b ≤ d) :
    μ.real {ω | d ≤ report ω ∧ report ω - (∑ i, X i ω) / n ≤ b} ≤
      Real.exp (-(n : ℝ)*(d-b)^2/2) :=
  DecodingAttribution.gap_tail μ hn X indep meas bounded center report d b hdb
end

section
open DecodingAttribution
theorem benchmark_bound :
    Real.exp (-(1192 : ℝ)*((0.12 : ℝ)-0.045)^2/2) < 1/25 :=
  DecodingAttribution.benchmark_bound
end

section
open DecodingAttribution
theorem pair_order {m : ℕ} (lengths : Counts m) (E : Alignment m) (h : Valid lengths E)
    (a b : Fin m) (i j k l : ℕ) (hij : ((a, i), (b, j)) ∈ pairs E)
    (hkl : ((a, k), (b, l)) ∈ pairs E) :
    (i < k ∧ j < l) ∨ (i = k ∧ j = l) ∨ (k < i ∧ l < j) :=
  DecodingAttribution.pair_order lengths E h a b i j k l hij hkl
end

section
open DecodingAttribution
theorem conflict_bound {m : ℕ} {ι : Type} [DecidableEq ι]
    (lengths : Counts m) (E : Alignment m) (h : Valid lengths E)
    (a b : Fin m) (S : Finset ι) (x y rank : ι → ℕ) (K : ℕ)
    (bounded : ∀ t ∈ S, rank t < K)
    (separate : ∀ t ∈ S, ∀ u ∈ S, rank t = rank u →
      ((x t < x u ∧ y t < y u) ∨ (x t = x u ∧ y t = y u) ∨
        (x u < x t ∧ y u < y t)) → t = u) :
    S.card - K ≤
      (S.filter fun t => ((a, x t), (b, y t)) ∉ pairs E).card :=
  DecodingAttribution.conflict_bound lengths E h a b S x y rank K bounded separate
end

section
open DecodingAttribution
theorem allWindowsValid (n : ℕ) (hn : 4 ≤ n) :
    ∀ A ∈ windowDecode n :: windowDraws n, Valid (windowLengths n) A :=
  DecodingAttribution.allWindowsValid n hn
end

section
open DecodingAttribution
theorem allWindowsFeasible (n : ℕ) (hn : 4 ≤ n) :
    Feasible (windowLengths n) (windowDraws n) (windowDecode n) :=
  DecodingAttribution.allWindowsFeasible n hn
end

section
open DecodingAttribution
theorem allWindowsFrequency (n : ℕ) (hn : 4 ≤ n) :
    ∀ A ∈ windowDraws n, ∀ C ∈ A, C ≠ windowAnchor n →
      ((windowDraws n).filter fun D => decide (C ∈ D)).length =
        if C.card = 1 then 2 else 1 :=
  DecodingAttribution.allWindowsFrequency n hn
end

section
open DecodingAttribution
theorem allWindowsAnchored (n : ℕ) (hn : 4 ≤ n) :
    ∀ A ∈ windowDraws n, ∃ T, A = windowAnchor n :: T ∧ windowAnchor n ∉ T :=
  DecodingAttribution.allWindowsAnchored n hn
end

section
open DecodingAttribution
theorem allWindowsScore (n : ℕ) (hn : 4 ≤ n) :
    weightedScore (windowDraws n) (windowDecode n) = 2*(n-1) + 2*n :=
  DecodingAttribution.allWindowsScore n hn
end

section
open DecodingAttribution
theorem allWindowsOptimal (n : ℕ) (hn : 4 ≤ n) :
    Maximizes (windowLengths n) (windowDraws n) (windowDecode n) ∧
      ∀ B : Alignment n, Maximizes (windowLengths n) (windowDraws n) B →
        weightedScore (windowDraws n) B = 2*(n-1) + 2*n ∧ B.length = n+1 ∧
        pairs B = pairs [windowAnchor n] :=
  DecodingAttribution.allWindowsOptimal n hn
end

section
open DecodingAttribution
theorem allWindowsPairCount (n j : ℕ) (hn : 4 ≤ n) (hj : j+2 ≤ n) :
    (pairs (windowDraw n j)).card = 1 + j.choose 2 + (n-j-2).choose 2 :=
  DecodingAttribution.allWindowsPairCount n j hn hj
end

section
open DecodingAttribution
theorem allWindowsMetrics (n : ℕ) (hn : 4 ≤ n) :
    (pairs [windowAnchor n]).card = 1 ∧
      ∀ R ∈ windowDraws n, pairs [windowAnchor n] ⊆ pairs R ∧
        4 + (n-2)*(n-4) ≤ 4*(pairs R).card ∧ 1 ≤ R.length ∧ R.length ≤ 5 :=
  DecodingAttribution.allWindowsMetrics n hn
end

section
open DecodingAttribution
theorem allWindowsMaximizer (n : ℕ) (hn : 4 ≤ n) :
    Maximizes (windowLengths n) (windowDraws n) (windowDecode n) ∧
      ∀ B : Alignment n, Maximizes (windowLengths n) (windowDraws n) B →
        weightedScore (windowDraws n) B = 2*(n-1) + 2*n ∧ B.length = n+1 ∧
        pairs B = pairs [windowAnchor n] ∧
        ∀ R ∈ windowDraws n, ((n : ℚ)+1)/5 ≤ expansion B R ∧
          precision B R = 1 ∧ «recall» B R ≤ 4 / (4 + ((n-2 : ℕ) : ℚ) * (n-4 : ℕ)) :=
  DecodingAttribution.allWindowsMaximizer n hn
end

section
open DecodingAttribution
theorem allWindowsLength (n j : ℕ) (hj : j+2 ≤ n) :
    (windowDraw n j).length =
      3 + (if 0 < j then 1 else 0) + (if j+2 < n then 1 else 0) :=
  DecodingAttribution.allWindowsLength n j hj
end

section
open DecodingAttribution
theorem windowExtrema (n : ℕ) (hn : 4 ≤ n) (B : Alignment n)
    (opt : Maximizes (windowLengths n) (windowDraws n) B) :
    let k := 4 + (n-2)*(n-4) + n%2
    let R := windowDraw n (n/2-1)
    R ∈ windowDraws n ∧ expansion B R = ((n : ℚ)+1)/5 ∧ «recall» B R = 4 / k ∧
      ∀ A ∈ windowDraws n, expansion B R ≤ expansion B A ∧ «recall» B A ≤ «recall» B R :=
  DecodingAttribution.windowExtrema n hn B opt
end

section
open DecodingAttribution
theorem omissionFloor_le {α γ : Type} [DecidableEq α] (F : Finset α) (G : Finset γ)
    (families : γ → Finset α) (lower : γ → ℕ) (q : ℕ)
    (O : Finset α) (hO : O ⊆ F) (hq : O.card ≤ q) :
    omissionFloor F G families lower q ≤ remaining G families lower O :=
  DecodingAttribution.omissionFloor_le F G families lower q O hO hq
end

section
open DecodingAttribution
theorem omissionFloor_attained {α γ : Type} [DecidableEq α] (F : Finset α) (G : Finset γ)
    (families : γ → Finset α) (lower : γ → ℕ) (q : ℕ) :
    ∃ O ⊆ F, O.card ≤ q ∧ omissionFloor F G families lower q = remaining G families lower O :=
  DecodingAttribution.omissionFloor_attained F G families lower q
end

section
open DecodingAttribution
theorem omission_residual {α γ ι : Type} [DecidableEq α]
    (F : Finset α) (G : Finset γ) (families : γ → Finset α) (lower : γ → ℕ) (q : ℕ)
    (outside : γ → Finset ι) (owner : γ → ι → α)
    (O : Finset α) (hO : O ⊆ F) (hq : O.card ≤ q)
    (localBound : ∀ g ∈ G, Disjoint (families g) O → lower g ≤ (outside g).card)
    (incidence : ∀ g ∈ G, ∀ t ∈ outside g, owner g t ∈ families g) :
    omissionFloor F G families lower q ≤
      ∑ g ∈ G, ((outside g).filter (fun t => owner g t ∉ O)).card :=
  DecodingAttribution.omission_residual F G families lower q outside owner O hO hq localBound incidence
end

section
open DecodingAttribution
theorem omission_spread {α γ ι : Type} [DecidableEq α]
    (F : Finset α) (G : Finset γ) (families : γ → Finset α) (lower : γ → ℕ) (q : ℕ)
    (outside : γ → Finset ι) (owner : γ → ι → α)
    (localBound : ∀ g ∈ G, lower g ≤ (outside g).card)
    (incidence : ∀ g ∈ G, ∀ t ∈ outside g, owner g t ∈ families g)
    (within : ∀ g ∈ G, families g ⊆ F)
    (pos : 0 < omissionFloor F G families lower q) :
    q < (G.biUnion fun g => (outside g).image (owner g)).card :=
  DecodingAttribution.omission_spread F G families lower q outside owner localBound incidence within pos
end

section
open DecodingAttribution
theorem omission_sharp {α γ : Type} [DecidableEq α] (F : Finset α) (G : Finset γ)
    (families : γ → Finset α) (lower : γ → ℕ) (q : ℕ)
    (hne : ∀ g, (families g).Nonempty) :
    ∃ O ⊆ F, O.card ≤ q ∧ ∃ f : γ → α, (∀ g, f g ∈ families g) ∧
      omissionFloor F G families lower q =
        ∑ g ∈ G, if f g ∉ O then lower g else 0 :=
  DecodingAttribution.omission_sharp F G families lower q hne
end

section
open DecodingAttribution
theorem omission_combine {α γ : Type} [DecidableEq α] [DecidableEq γ]
    (F J : Finset α) (G H : Finset γ) (families : γ → Finset α) (lower : γ → ℕ) (q : ℕ)
    (left : ∀ g ∈ G, families g ⊆ F)
    (right : ∀ g ∈ H, families g ⊆ J) (hv : Disjoint F J) (he : Disjoint G H) :
    omissionFloor (F ∪ J) (G ∪ H) families lower q =
      combineFloors (omissionFloor F G families lower) (omissionFloor J H families lower) q :=
  DecodingAttribution.omission_combine F J G H families lower q left right hv he
end

section
open DecodingAttribution
theorem omission_zero_iff {α γ : Type} [DecidableEq α]
    (F : Finset α) (G : Finset γ) (families : γ → Finset α) (lower : γ → ℕ) (q : ℕ) :
    omissionFloor F G families lower q = 0 ↔
      ∃ O ⊆ F, O.card ≤ q ∧ ∀ g ∈ G, 0 < lower g → ∃ a ∈ families g, a ∈ O :=
  DecodingAttribution.omission_zero_iff F G families lower q
end

section
open DecodingAttribution
theorem robust_conflict {α γ ι : Type} [DecidableEq α] [DecidableEq ι]
    (F : Finset α) (G : Finset γ) (families : γ → Finset α) (q : ℕ)
    (lengths : γ → Counts 2) (E : γ → Alignment 2) (valid : ∀ g ∈ G, Valid (lengths g) (E g))
    (S : γ → Finset ι) (x y rank : γ → ι → ℕ) (K : γ → ℕ) (owner : γ → ι → α)
    (bounded : ∀ g ∈ G, ∀ t ∈ S g, rank g t < K g)
    (separate : ∀ g ∈ G, ∀ t ∈ S g, ∀ u ∈ S g, rank g t = rank g u →
      ((x g t < x g u ∧ y g t < y g u) ∨ (x g t = x g u ∧ y g t = y g u) ∨
        (x g u < x g t ∧ y g u < y g t)) → t = u)
    (incidence : ∀ g ∈ G, ∀ t ∈ S g, owner g t ∈ families g)
    (O : Finset α) (hO : O ⊆ F) (hq : O.card ≤ q) :
    omissionFloor F G families (fun g => (S g).card - K g) q ≤
      ∑ g ∈ G, ((S g).filter (fun t =>
        ((0,x g t),(1,y g t)) ∉ pairs (E g) ∧ owner g t ∉ O)).card :=
  DecodingAttribution.robust_conflict F G families q lengths E valid S x y rank K owner bounded separate incidence O hO hq
end

section
open DecodingAttribution
theorem omission_tradeoff {α γ ι : Type} [DecidableEq α]
    (F : Finset α) (G : Finset γ) (families : γ → Finset α) (lower : γ → ℕ) (q : ℕ)
    (outside other : γ → Finset ι) (owner : γ → ι → α)
    (O : Finset α) (hO : O ⊆ F) (hq : O.card ≤ q)
    (localBound : ∀ g ∈ G, Disjoint (families g) O → lower g ≤ (outside g).card)
    (incidence : ∀ g ∈ G, ∀ t ∈ outside g, owner g t ∈ families g)
    (covered : ∀ g ∈ G, ∀ t ∈ outside g, owner g t ∈ O ∨ t ∈ other g) :
    omissionFloor F G families lower q ≤
      ∑ g ∈ G, ((other g).filter (fun t => owner g t ∉ O)).card :=
  DecodingAttribution.omission_tradeoff F G families lower q outside other owner O hO hq localBound incidence covered
end

section
open DecodingAttribution
theorem omission_dichotomy {α γ ι : Type} [DecidableEq α]
    (F : Finset α) (G : Finset γ) (families : γ → Finset α) (lower : γ → ℕ) (q : ℕ)
    (outside : γ → Finset ι) (owner : γ → ι → α)
    (localBound : ∀ g ∈ G, lower g ≤ (outside g).card)
    (incidence : ∀ g ∈ G, ∀ t ∈ outside g, owner g t ∈ families g)
    (within : ∀ g ∈ G, families g ⊆ F)
    (A B : Finset α) (covered : ∀ g ∈ G, ∀ t ∈ outside g, owner g t ∈ A ∪ B)
    (pos : 0 < omissionFloor F G families lower (2*q)) :
    q < A.card ∨ q < B.card :=
  DecodingAttribution.omission_dichotomy F G families lower q outside owner localBound incidence within A B covered pos
end

end DecodingAttributionChallenge
