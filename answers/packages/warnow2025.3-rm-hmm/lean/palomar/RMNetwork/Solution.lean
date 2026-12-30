module
public import RMNetwork.Main
public section

namespace RMNetworkChallenge
open MeasureTheory ProbabilityTheory Filter Finset MvPolynomial
open scoped Classical

section
open RMNetwork
theorem retic_limit {n r : ℕ} (N : Network n r) (hN : N.Valid) :
    r + 2 ≤ n :=
  RMNetwork.retic_limit N hN
end

section
open RMNetwork
theorem finiteCandidates (n : ℕ) (taxa : 2 ≤ n) :
    ∃ candidates : List (Candidate n), Exhaustive candidates :=
  RMNetwork.finiteCandidates n taxa
end

section
open RMNetwork
theorem evaluationBound {n : ℕ} (candidates : List (Candidate n)) (s : ℕ) :
    (stageSchedule s candidates).length *
        (s+1)^2 ≤ s * (s+1)^2 * candidates.length :=
  RMNetwork.evaluationBound candidates s
end

section
open RMLogDet
theorem detErrorSharp {k : ℕ} (alphabet : 2 ≤ k) (A A' : Table k)
    (hA : probabilityTable A) (hA' : probabilityTable A')
    (ε : ℝ) (close : ∀ i h, |A i h - A' i h| ≤ ε) :
    |A.det - A'.det| ≤ ((k : ℝ) / (k:ℝ)^(k-1)) * ε :=
  RMLogDet.detErrorSharp alphabet A A' hA hA' ε close
end

section
open RMLogDet
theorem detError {k : ℕ} (alphabet : 2 ≤ k) (A A' : Table k)
    (hA : probabilityTable A) (hA' : probabilityTable A')
    (ε : ℝ) (close : ∀ i h, |A i h - A' i h| ≤ ε) :
    |A.det - A'.det| ≤ detConstant k * ε :=
  RMLogDet.detError alphabet A A' hA hA' ε close
end

section
open RMNetwork
theorem windowConsistent {n r q k : ℕ} (taxa : 2 ≤ n) (alphabet : 2 ≤ q)
    (N : Network n r) (hN : N.Valid) (μ p : ℝ) (params : Admissible q μ p)
    (candidates : List (Candidate n)) (complete : Exhaustive candidates)
    (fallback : Candidate n) (len : 2^(n-1) ≤ k) :
    Filter.Tendsto (Window.successMass k (q := q) N μ p candidates fallback) Filter.atTop (nhds 1) :=
  RMNetwork.windowConsistent taxa alphabet N hN μ p params candidates complete fallback len
end

section
open RMNetwork
theorem gridConsistent {n r q : ℕ} (taxa : 2 ≤ n) (alphabet : 2 ≤ q)
    (N : Network n r) (hN : N.Valid) (μ p : ℝ) (params : Admissible q μ p)
    (candidates : List (Candidate n)) (complete : Exhaustive candidates)
    (fallback : Candidate n) :
    Filter.Tendsto (successMass (q := q) N μ p candidates fallback) Filter.atTop (nhds 1) :=
  RMNetwork.gridConsistent taxa alphabet N hN μ p params candidates complete fallback
end

section
open RMLogDet
theorem tripleRead (d : Fin 3 → ℝ) (s : Shape) (key : realizesShape d s) :
    readTriple 0 d = some s :=
  RMLogDet.tripleRead d s key
end

section
open RMLogDet
theorem lookupCorrect {n : ℕ} {Y : Type*}
    (rows : List ((Triple n → Shape) × Y)) (key : Triple n → Shape) (truth : Y)
    (hit : (key,truth) ∈ rows)
    (unique : ∀ v, (key,v) ∈ rows → v = truth) :
    lookupKey rows (fun t => some (key t)) = some truth :=
  RMLogDet.lookupCorrect rows key truth hit unique
end

section
open RMLogDet
theorem finiteGap {n k : ℕ} (target : Pair n → Table k) :
    ∃ Δ, separated target Δ :=
  RMLogDet.finiteGap target
end

section
open RMLogDet
theorem strongImproved {Ω Topology : Type*} [MeasurableSpace Ω] {n k B : ℕ} {size : ℕ → ℕ}
    (taxa : 3 ≤ n) (alphabet : 2 ≤ k)
    (sizes : ∀ j, 1 ≤ size j ∧ size j ≤ B)
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (locus : Loci Ω size n k) (meas : ∀ j, Measurable (locus j))
    (indep : iIndepFun (fun j ω => locus j ω) μ)
    (target : Pair n → Table k) (tables : ∀ e, probabilityTable (target e))
    (key : Triple n → Shape) (sourceKey : populationKey target key)
    (decode : (Triple n → Option Shape) → Option Topology) (truth : Topology)
    (decodeCorrect : decode (fun t => some (key t)) = some truth)
    (Δ : ℝ) (gap : separated target Δ)
    (bias : ∀ᶠ L in atTop, ∀ e i h, |(∫ ω, pooled locus L ω e i h ∂μ) - target e i h| ≤
      tolerance L / (8 * ((k:ℝ) / (k:ℝ)^(k-1)))) :
    ∀ᵐ ω ∂μ, ∀ᶠ L in atTop, estimate locus decode L ω = some truth :=
  RMLogDet.strongImproved taxa alphabet sizes μ locus meas indep target tables key sourceKey decode truth decodeCorrect Δ gap bias
end

section
open RMLogDet
theorem strongRecovery {Ω Topology : Type*} [MeasurableSpace Ω] {n k B : ℕ} {size : ℕ → ℕ}
    (taxa : 3 ≤ n) (alphabet : 2 ≤ k)
    (sizes : ∀ j, 1 ≤ size j ∧ size j ≤ B)
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (locus : Loci Ω size n k) (meas : ∀ j, Measurable (locus j))
    (indep : iIndepFun (fun j ω => locus j ω) μ)
    (target : Pair n → Table k) (tables : ∀ e, probabilityTable (target e))
    (key : Triple n → Shape) (sourceKey : populationKey target key)
    (decode : (Triple n → Option Shape) → Option Topology) (truth : Topology)
    (decodeCorrect : decode (fun t => some (key t)) = some truth)
    (Δ : ℝ) (gap : separated target Δ)
    (bias : ∀ᶠ L in atTop, biasWithin μ locus target L) :
    ∀ᵐ ω ∂μ, ∀ᶠ L in atTop, estimate locus decode L ω = some truth :=
  RMLogDet.strongRecovery taxa alphabet sizes μ locus meas indep target tables key sourceKey decode truth decodeCorrect Δ gap bias
end

section
open RMNetwork
theorem sizeIdentifies {n r t q k : ℕ} (taxa : 2 ≤ n) (alphabet : 2 ≤ q)
    (N : Network n r) (M : Network n t) (hN : N.Valid) (hM : M.Valid)
    (μ p μ' p' : ℝ) (params : Admissible q μ p) (params' : Admissible q μ' p')
    (len : 2^r + 2^t ≤ k)
    (block : ∀ w : Word n q k,
       wordLaw N μ p (List.ofFn w) = wordLaw M μ' p' (List.ofFn w)) :
    N.Isomorphic M ∧ r = t ∧ μ = μ' ∧ (0 < r → p = p') :=
  RMNetwork.sizeIdentifies taxa alphabet N M hN hM μ p μ' p' params params' len block
end

section
open RMNetwork
theorem shortIdentifies {n r t q k : ℕ} (taxa : 2 ≤ n) (alphabet : 2 ≤ q)
    (N : Network n r) (M : Network n t) (hN : N.Valid) (hM : M.Valid)
    (μ p μ' p' : ℝ) (params : Admissible q μ p) (params' : Admissible q μ' p')
    (len : 2^(n-1) ≤ k)
    (block : ∀ w : Word n q k,
       wordLaw N μ p (List.ofFn w) = wordLaw M μ' p' (List.ofFn w)) :
    N.Isomorphic M ∧ r = t ∧ μ = μ' ∧ (0 < r → p = p') :=
  RMNetwork.shortIdentifies taxa alphabet N M hN hM μ p μ' p' params params' len block
end

section
open RMNetwork
theorem blockIdentifies {n r t q : ℕ} (taxa : 2 ≤ n) (alphabet : 2 ≤ q)
    (N : Network n r) (M : Network n t) (hN : N.Valid) (hM : M.Valid)
    (μ p μ' p' : ℝ) (params : Admissible q μ p) (params' : Admissible q μ' p')
    (block : ∀ w : Word n q (blockLength n),
       wordLaw N μ p (List.ofFn w) = wordLaw M μ' p' (List.ofFn w)) :
    N.Isomorphic M ∧ r = t ∧ μ = μ' ∧ (0 < r → p = p') :=
  RMNetwork.blockIdentifies taxa alphabet N M hN hM μ p μ' p' params params' block
end

section
open RMLogDet
theorem mass_maclaurin {k : ℕ} (alphabet : 2 ≤ k) (p : Fin k → ℝ)
    (hp : ∀ j, 0 ≤ p j) (hm : ∑ j, p j = 1) :
    (∑ i, ∏ j ∈ univ.erase i, p j) ≤ (k : ℝ) / (k : ℝ)^(k-1) :=
  RMLogDet.mass_maclaurin alphabet p hp hm
end

section
open RMLogDet
theorem tableRecovery {Ω Topology : Type*} [MeasurableSpace Ω] {n k B : ℕ} {size : ℕ → ℕ}
    (taxa : 3 ≤ n) (alphabet : 2 ≤ k)
    (sizes : ∀ j, 1 ≤ size j ∧ size j ≤ B)
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (locus : Loci Ω size n k) (meas : ∀ j, Measurable (locus j))
    (indep : iIndepFun (fun j ω => locus j ω) μ)
    (target : Pair n → Table k) (tables : ∀ e, probabilityTable (target e))
    (key : Triple n → Shape)
    (source : ∀ t, realizesShape (fun j => (target (triplePair t j)).det) (key t))
    (rows : List ((Triple n → Shape) × Topology)) (truth : Topology)
    (hit : (key,truth) ∈ rows)
    (unique : ∀ v, (key,v) ∈ rows → v = truth)
    (bias : ∀ᶠ L in atTop, ∀ e i h, |(∫ ω, pooled locus L ω e i h ∂μ) - target e i h| ≤
      tolerance L / (8 * ((k:ℝ) / (k:ℝ)^(k-1)))) :
    ∀ᵐ ω ∂μ, ∀ᶠ L in atTop, estimate locus (lookupKey rows) L ω = some truth :=
  RMLogDet.tableRecovery taxa alphabet sizes μ locus meas indep target tables key source rows truth hit unique bias
end

section
open RMNetwork
theorem means_control {Ω : Type*} [MeasurableSpace Ω] {D : Type} [Fintype D]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (X : D → ℕ → Ω → ℝ)
    (s : D → ℝ) (B : ℝ) (bp : 0 < B)
    (meas : ∀ i j, Measurable (X i j)) (indep : ∀ i, iIndepFun (X i) μ)
    (bd : ∀ i j ω, X i j ω ∈ Set.Icc 0 B)
    (mean : ∀ i j, ∫ ω, X i j ω ∂μ = s i) :
    (∀ r : ℕ, 0 < r →
      μ.real {ω | ∃ i, 1/(r:ℝ)^2 < |average X r ω i - s i|} ≤
        2 * (Fintype.card D : ℝ) * Real.exp (-2 * (r:ℝ)^2 / B^2)) ∧
    ∀ᵐ ω ∂μ, ∀ᶠ r : ℕ in atTop, ∀ i, |average X r ω i - s i| ≤ 1/(r:ℝ)^2 :=
  RMNetwork.means_control μ X s B bp meas indep bd mean
end

section
open RMLogDet
theorem detOptimal {k : ℕ} (alphabet : 2 ≤ k) (C : ℝ)
    (lip : ∀ A A' : Table k, probabilityTable A → probabilityTable A' →
      ∀ ε : ℝ, (∀ i j, |A i j - A' i j| ≤ ε) → |A.det - A'.det| ≤ C * ε) :
    (k : ℝ) / (k : ℝ)^(k-1) ≤ C :=
  RMLogDet.detOptimal alphabet C lip
end

section
open RMLogDet
theorem finiteRecovery {Ω Topology : Type*} [MeasurableSpace Ω] {n k B L : ℕ} {size : ℕ → ℕ}
    (taxa : 3 ≤ n) (alphabet : 2 ≤ k) (positiveL : 0 < L)
    (sizes : ∀ j, 1 ≤ size j ∧ size j ≤ B)
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (locus : Loci Ω size n k) (meas : ∀ j, Measurable (locus j))
    (indep : iIndepFun (fun j ω => locus j ω) μ)
    (target : Pair n → Table k) (tables : ∀ e, probabilityTable (target e))
    (key : Triple n → Shape) (sourceKey : populationKey target key)
    (decode : (Triple n → Option Shape) → Option Topology) (truth : Topology)
    (decodeCorrect : decode (fun t => some (key t)) = some truth)
    (Δ : ℝ) (gap : separated target Δ) (small : 2 * tolerance L < Δ)
    (bias : biasWithin μ locus target L) :
    (μ {ω | estimate locus decode L ω ≠ some truth}).toReal
      ≤ 2 * (n.choose 2 : ℝ) * (k : ℝ)^2
        * Real.exp (-(effectiveCount size L * (tolerance L)^2) / (32 * (detConstant k)^2)) :=
  RMLogDet.finiteRecovery taxa alphabet positiveL sizes μ locus meas indep target tables key sourceKey decode truth decodeCorrect Δ gap small bias
end

section
open RMLogDet
theorem improvedRecovery {Ω Topology : Type*} [MeasurableSpace Ω] {n k B L : ℕ} {size : ℕ → ℕ}
    (taxa : 3 ≤ n) (alphabet : 2 ≤ k) (positiveL : 0 < L)
    (sizes : ∀ j, 1 ≤ size j ∧ size j ≤ B)
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (locus : Loci Ω size n k) (meas : ∀ j, Measurable (locus j))
    (indep : iIndepFun (fun j ω => locus j ω) μ)
    (target : Pair n → Table k) (tables : ∀ e, probabilityTable (target e))
    (key : Triple n → Shape) (sourceKey : populationKey target key)
    (decode : (Triple n → Option Shape) → Option Topology) (truth : Topology)
    (decodeCorrect : decode (fun t => some (key t)) = some truth)
    (Δ : ℝ) (gap : separated target Δ) (small : 2 * tolerance L < Δ)
    (bias : ∀ e i h, |(∫ ω, pooled locus L ω e i h ∂μ) - target e i h| ≤
      tolerance L / (8 * ((k:ℝ) / (k:ℝ)^(k-1)))) :
    (μ {ω | estimate locus decode L ω ≠ some truth}).toReal
      ≤ 2 * (n.choose 2 : ℝ) * (k : ℝ)^2
        * Real.exp (-(effectiveCount size L * (tolerance L)^2) / (32 * ((k:ℝ) / (k:ℝ)^(k-1))^2)) :=
  RMLogDet.improvedRecovery taxa alphabet positiveL sizes μ locus meas indep target tables key sourceKey decode truth decodeCorrect Δ gap small bias
end

section
open RMNetwork
theorem signConsistent {Ω : Type*} [MeasurableSpace Ω] {D I Y : Type} [Fintype D] [Finite I]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (X : D → ℕ → Ω → ℝ)
    (s : D → ℝ) (B : ℝ) (bp : 0 < B)
    (meas : ∀ i j, Measurable (X i j)) (indep : ∀ i, iIndepFun (X i) μ)
    (bd : ∀ i j ω, X i j ω ∈ Set.Icc 0 B)
    (mean : ∀ i j, ∫ ω, X i j ω ∂μ = s i)
    (y : ℕ → Ω → D → ℝ)
    (readings : ∀ r : ℕ, 0 < r → ∀ ω i, |y r ω i - average X r ω i| ≤ 1/(r:ℝ)^2)
    (P : I → MvPolynomial D ℝ) (decode : (I → ℤ) → Y)
    (truth : Y) (key : decideSigns P decode 0 s = truth) :
    (∀ᶠ r : ℕ in atTop,
      μ.real {ω | decideSigns P decode (1/(r:ℝ)) (y r ω) ≠ truth} ≤
        2 * (Fintype.card D : ℝ) * Real.exp (-2 * (r:ℝ)^2 / B^2)) ∧
    ∀ᵐ ω ∂μ, ∀ᶠ r : ℕ in atTop, decideSigns P decode (1/(r:ℝ)) (y r ω) = truth :=
  RMNetwork.signConsistent μ X s B bp meas indep bd mean y readings P decode truth key
end

section
open RMNetwork
theorem orderedConsistent {Ω : Type*} [MeasurableSpace Ω] {D I Y : Type} [Fintype D] [Finite I]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (X : D → ℕ → Ω → ℝ)
    (s : D → ℝ) (B : ℝ) (bp : 0 < B)
    (meas : ∀ i j, Measurable (X i j)) (indep : ∀ i, iIndepFun (X i) μ)
    (bd : ∀ i j ω, X i j ω ∈ Set.Icc 0 B)
    (mean : ∀ i j, ∫ ω, X i j ω ∂μ = s i)
    (y : ℕ → Ω → D → ℝ)
    (readings : ∀ r : ℕ, 0 < r → ∀ ω i, |y r ω i - average X r ω i| ≤ 1/(r:ℝ)^2)
    (P : I → MvPolynomial D ℝ) (test : Y → (I → ℤ) → Bool)
    (order pre post : List Y) (truth : Y)
    (rank : order = pre ++ truth :: post)
    (hit : test truth (fun i => guarded 0 (eval s (P i))) = true)
    (exclude : ∀ c ∈ pre, test c (fun i => guarded 0 (eval s (P i))) ≠ true) :
    (∀ᶠ r : ℕ in atTop,
      μ.real {ω |
        decideSigns P (fun key => order.find? (fun c => test c key)) (1/(r:ℝ)) (y r ω) ≠ some truth} ≤
        2 * (Fintype.card D : ℝ) * Real.exp (-2 * (r:ℝ)^2 / B^2)) ∧
    ∀ᵐ ω ∂μ, ∀ᶠ r : ℕ in atTop,
      decideSigns P (fun key => order.find? (fun c => test c key)) (1/(r:ℝ)) (y r ω) = some truth :=
  RMNetwork.orderedConsistent μ X s B bp meas indep bd mean y readings P test order pre post truth rank hit exclude
end

end RMNetworkChallenge
