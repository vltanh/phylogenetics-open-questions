module

public import CamusQuartetStop.Main

@[expose] public noncomputable section

namespace CamusQuartetStopChallenge

open CamusQuartetStop Finset Filter
open scoped BigOperators Classical Topology

theorem msc_excess {State : Type*} [Fintype State] (w length : State → ℝ)
    (display : State → Resolution) (hw : isLaw w)
    (hpos : ∀ s, 0 < w s ∧ 0 < length s)
    (hmissing : ∃ q : Resolution, ∀ s, display s ≠ q) (q : Resolution) :
    excess (mixture w length display) q =
      ∑ s, w s * (if display s = q then 1 - Real.exp (-length s) else 0) ∧
    (0 < excess (mixture w length display) q ↔ ∃ s, display s = q) := by
  exact CamusQuartetStop.msc_excess w length display hw hpos hmissing q

theorem hidden_gall {Ω : Type*} (joined separate : Ω → ℝ)
    («λ» x y : ℝ) («hλ» : 0 < «λ» ∧ «λ» < 1) (hx : 0 < x) (hy : 0 < y) :
    ∃ stem : ℝ, 0 < stem ∧
      ∀ ω, (1 - «λ») * stemLaw joined separate (Real.exp (-x)) ω +
            «λ» * stemLaw joined separate (Real.exp (-(x+y))) ω =
          stemLaw joined separate (Real.exp (-stem)) ω := by
  exact CamusQuartetStop.hidden_gall joined separate «λ» x y «hλ» hx hy

theorem simultaneous_filter {A : Type*} [Fintype A] {ℓ : ℕ}
    (law : Fin ℓ → (A → Resolution) → ℝ) (truth : A → Resolution → ℝ)
    (hlaw : ∀ j, isLaw (law j)) (htruth : ∀ a, isLaw (truth a)) (hℓ : 0 < ℓ)
    (ε η : ℝ) (hε : 0 < ε) (hη : 0 ≤ η)
    (herror : ∀ j a q r,
      |countGapMean (law j) a q r - (truth a q - truth a r)| ≤ 2 * η) :
    simultaneousFailure law truth ε η ≤
      6 * (Fintype.card A : ℝ) * Real.exp (-(ℓ : ℝ) * ε^2 / 2) := by
  exact CamusQuartetStop.simultaneous_filter law truth hlaw htruth hℓ ε η hε hη herror

theorem lower_bound_and_saturation {E Q : Type*} [DecidableEq E] [DecidableEq Q]
    (edges : Finset E) (compatible : Finset E → Prop) [DecidablePred compatible]
    (gain : E → Finset Q) (certified trueGain : Finset Q)
    (hempty : compatible ∅) (hsub : certified ⊆ trueGain) (F : Finset E)
    (hF : F ⊆ edges) (hcompatible : compatible F) (hcovers : covers gain F trueGain) :
    coverBudget edges compatible gain certified ≤ coverBudget edges compatible gain trueGain ∧
    coverBudget edges compatible gain trueGain ≤ F.card ∧
    (∀ k : ℕ, coverBudget edges compatible gain certified ≤ k ↔
      scoreAt edges compatible gain certified k = certified.card) := by
  exact CamusQuartetStop.lower_bound_and_saturation edges compatible gain certified trueGain hempty hsub F hF hcompatible hcovers

theorem packing_lower_bound {E Q : Type*} [DecidableEq E] [DecidableEq Q]
    (edges : Finset E) (compatible : Finset E → Prop) [DecidablePred compatible]
    (gain : E → Finset Q) (certified witness : Finset Q) (hw : witness ⊆ certified)
    (hdisjoint : ∀ q ∈ witness, ∀ r ∈ witness, q ≠ r →
      Disjoint (support edges gain q) (support edges gain r)) :
    (witness.card : WithTop ℕ) ≤ coverBudget edges compatible gain certified := by
  exact CamusQuartetStop.packing_lower_bound edges compatible gain certified witness hw hdisjoint

theorem clade_witness_separation {Taxon E Q : Type*} [DecidableEq Taxon] [DecidableEq Q]
    (edges : Finset E) (gain : E → Finset Q)
    (clade : Q → Finset Taxon) (recipient : E → Finset Taxon)
    (tips : Q → Finset Taxon) (family : Set (Finset Taxon))
    (hlaminar : laminar family)
    (hclade : ∀ q, clade q ∈ family ∧ tips q ⊆ clade q)
    (hrecipient : ∀ e, recipient e ∈ family)
    (hchanged : ∀ e q, q ∈ gain e → ¬ Disjoint (recipient e) (tips q) ∧
      ¬ tips q ⊆ recipient e)
    (q r : Q) (hdisjoint : Disjoint (clade q) (clade r)) :
    Disjoint (support edges gain q) (support edges gain r) := by
  exact CamusQuartetStop.clade_witness_separation edges gain clade recipient tips family hlaminar hclade hrecipient hchanged q r hdisjoint

theorem productiveFacts (e : Addition) (he : e ∈ plateauEdges) :
    (plateauGain e).card ≤ 2 ∧ (∃ i ∈ cyclePath e, 9 ≤ i.val ∧ i.val ≤ 13) ∧
    (1 < (plateauGain e).card → ∀ i : Fin 16, 9 ≤ i.val → i.val ≤ 13 → i ∈ cyclePath e) ∧
    (∀ i ∈ cyclePath e, i.val ≤ 14) ∧
    2 ≤ (cyclePath e).card ∧ (∀ i ∈ cyclePath e, 8 ≤ i.val) := by
  exact CamusQuartetStop.productiveFacts e he

theorem productiveTriple :
    ({(1,2),(4,9),(6,5)} : Finset Addition) ⊆ plateauEdges ∧
    plateauCompatible {(1,2),(4,9),(6,5)} ∧
    (gainUnion plateauGain {(1,2),(4,9),(6,5)} ∩ targets).card = 3 := by
  exact CamusQuartetStop.productiveTriple

theorem productiveDouble :
    ((0,7) : Addition) ∈ plateauEdges ∧ (plateauGain (0,7) ∩ targets).card = 2 := by
  exact CamusQuartetStop.productiveDouble

theorem pathLimit (F : Finset Addition) (hs : F ⊆ plateauEdges) (hc : plateauCompatible F) :
    F.card ≤ 3 := by
  exact CamusQuartetStop.pathLimit F hs hc

theorem plateauLimit (k : ℕ) (hk : 3 ≤ k) :
    scoreAt plateauEdges plateauCompatible plateauGain targets k = 3 := by
  exact CamusQuartetStop.plateauLimit k hk

theorem caterpillar_plateau :
    scoreAt plateauEdges plateauCompatible plateauGain targets 0 = 0 ∧
    scoreAt plateauEdges plateauCompatible plateauGain targets 1 = 2 ∧
    scoreAt plateauEdges plateauCompatible plateauGain targets 2 = 2 ∧
    scoreAt plateauEdges plateauCompatible plateauGain targets 3 = 3 := by
  exact CamusQuartetStop.caterpillar_plateau

theorem overlap {Ω : Type*} [Fintype Ω] (p r : Ω → ℝ) (hp : isLaw p) (hr : isLaw r) :
    ∑ i, min (p i) (r i) = 1 - totalVariation p r := by
  exact CamusQuartetStop.overlap p r hp hr

theorem normalized {Ω : Type*} [Fintype Ω] (ℓ : ℕ) (p : Ω → ℝ)
    (hp : isLaw p) : isLaw (productLaw ℓ p) := by
  exact CamusQuartetStop.normalized ℓ p hp

theorem productsTV {Ω : Type*} [Fintype Ω] (p r : Ω → ℝ) (hp : isLaw p) (hr : isLaw r)
    (ℓ : ℕ) : totalVariation (productLaw ℓ p) (productLaw ℓ r) ≤
      1 - (1 - totalVariation p r)^ℓ := by
  exact CamusQuartetStop.productsTV p r hp hr ℓ

theorem weightedTV {Ω : Type*} [Fintype Ω] (base altered : Ω → ℝ)
    (hbase : isLaw base) (halt : isLaw altered) (w : ℝ)
    (hw : 0 ≤ w ∧ w ≤ 1) (ℓ : ℕ) :
    totalVariation (productLaw ℓ (fun i => (1-w) * base i + w * altered i)) (productLaw ℓ base)
      ≤ 1 - (1 - w * totalVariation altered base)^ℓ := by
  exact CamusQuartetStop.weightedTV base altered hbase halt w hw ℓ

theorem rare_reticulation {Ω : Type*} [Fintype Ω] (base altered : Ω → ℝ)
    (hbase : isLaw base) (halt : isLaw altered) («λ» : ℝ)
    («hλ» : 0 ≤ «λ» ∧ «λ» ≤ 1) (ℓ : ℕ) :
    totalVariation
      (productLaw ℓ (fun ω => (1-«λ») * base ω + «λ» * altered ω))
      (productLaw ℓ base) ≤ 1 - (1 - «λ»)^ℓ := by
  exact CamusQuartetStop.rare_reticulation base altered hbase halt «λ» «hλ» ℓ

theorem testLimit {Ω : Type*} [Fintype Ω] (base altered : Ω → ℝ)
    (hbase : isLaw base) (halt : isLaw altered) (w : ℝ)
    (hw : 0 ≤ w ∧ w ≤ 1) (ℓ : ℕ) (test : (Fin ℓ → Ω) → ℝ)
    (ht : ∀ x, 0 ≤ test x ∧ test x ≤ 1) :
    (1 - w * totalVariation altered base)^ℓ ≤
      (∑ x, productLaw ℓ base x * test x) +
      (∑ x, productLaw ℓ (fun i => (1-w) * base i + w * altered i) x * (1 - test x)) := by
  exact CamusQuartetStop.testLimit base altered hbase halt w hw ℓ test ht

theorem localBudget {A : Type*} [Fintype A] [DecidableEq A] (S : Finset (A × Bool)) :
    coverBudget univ separated (fun e : A × Bool => {e}) S =
      if separated S then (S.card : WithTop ℕ) else ⊤ := by
  exact CamusQuartetStop.localBudget S

theorem allSites {Ω : Type*} [Fintype Ω] (p : Ω → ℝ) (success : Ω → Prop)
    [DecidablePred success] (m : ℕ) :
    (∑ x : Fin m → Ω, if ∀ a, success (x a) then productLaw m p x else 0) =
      (∑ i, if success i then p i else 0)^m := by
  exact CamusQuartetStop.allSites p success m

theorem graftLaw (g : ℝ) (q : Resolution) :
    (1-g) * mscMass (Real.log (10/3)) 0 q + g * mscMass (Real.log (10/3)) 1 q =
      ![4/5 - 7*g/10, 1/10 + 7*g/10, 1/10] q := by
  exact CamusQuartetStop.graftLaw g q

theorem radiusLevel (m ℓ : ℕ) (hm : 0 < m) (hℓ : 0 < ℓ)
    (α : ℝ) (ha : 0 < α) (ha' : α < 1) :
    0 < radius m ℓ α ∧ 6 * (m : ℝ) * Real.exp (-(ℓ : ℝ) * radius m ℓ α ^ 2 / 2) = α := by
  exact CamusQuartetStop.radiusLevel m ℓ hm hℓ α ha ha'

theorem confidence {A E : Type*} [Fintype A] [DecidableEq E] {ℓ : ℕ}
    (law : Fin ℓ → (A → Resolution) → ℝ) (truth : A → Resolution → ℝ)
    (hlaw : ∀ j, isLaw (law j)) (htruth : ∀ a, isLaw (truth a))
    (hm : 0 < Fintype.card A) (hℓ : 0 < ℓ)
    (α η : ℝ) (ha : 0 < α) (ha' : α < 1) (hη : 0 ≤ η)
    (herror : ∀ j a q r,
      |countGapMean (law j) a q r - (truth a q - truth a r)| ≤ 2 * η)
    (edges : Finset E) (compatible : Finset E → Prop) [DecidablePred compatible]
    (gain : E → Finset (A × Resolution)) (outside witness : Finset (A × Resolution))
    (F : Finset E) (he : compatible ∅) (hF : F ⊆ edges) (hc : compatible F)
    (hcov : covers gain F (population outside truth)) (hw : witness ⊆ outside)
    (hstrong : ∀ z ∈ witness, 2 * radius (Fintype.card A) ℓ α + 4 * η < excess (truth z.1) z.2)
    (hdis : ∀ z ∈ witness, ∀ u ∈ witness, z ≠ u →
      Disjoint (support edges gain z) (support edges gain u)) :
    (∑ x : Fin ℓ → A → Resolution,
      if bracket edges compatible gain
        (observed outside x (radius (Fintype.card A) ℓ α + 2 * η))
        (population outside truth) witness.card F.card
      then 0 else ∏ j, law j (x j)) ≤ α := by
  exact CamusQuartetStop.confidence law truth hlaw htruth hm hℓ α η ha ha' hη herror edges compatible gain outside witness F he hF hc hcov hw hstrong hdis

theorem crossingBound {Ω : Type*} [Fintype Ω] (p w : Ω → ℝ)
    (hp : isLaw p) (hw : ∀ u, 0 < w u) (mean : ∑ u, p u * w u ≤ 1)
    (n : ℕ) (b : ℝ) (hb : 0 < b) :
    b * (∑ x : Fin n → Ω, if crosses w b x then productLaw n p x else 0) ≤ 1 := by
  exact CamusQuartetStop.crossingBound p w hp hw mean n b hb

theorem factorMean {A : Type*} [Fintype A] (p : (A → Resolution) → ℝ)
    (hp : isLaw p) (a : A) (q r : Resolution) :
    (∀ x, 0 < factor a q r x) ∧
    ∑ x, p x * factor a q r x = 1 + countGapMean p a q r / 2 := by
  exact CamusQuartetStop.factorMean p hp a q r

theorem sequentialBudget {A E : Type*} [Fintype A] [DecidableEq E]
    (p : (A → Resolution) → ℝ) (hp : isLaw p)
    (n : ℕ) (α : ℝ) (ha : 0 < α) (hm : 0 < Fintype.card A)
    (outside Y : Finset (A × Resolution))
    (hnull : ∀ z ∈ outside, z ∉ Y → ∀ r, countGapMean p z.1 z.2 r ≤ 0)
    (edges : Finset E) (compatible : Finset E → Prop) [DecidablePred compatible]
    (gain : E → Finset (A × Resolution)) (F : Finset E)
    (he : compatible ∅) (hF : F ⊆ edges) (hc : compatible F)
    (hcov : covers gain F Y)
    (report : (Fin n → A → Resolution) → Finset (A × Resolution))
    (hreport : ∀ x, report x ⊆ sequential outside x (6 * Fintype.card A / α)) :
    (∑ x : Fin n → A → Resolution,
      if (F.card : WithTop ℕ) < coverBudget edges compatible gain (report x) then productLaw n p x else 0) ≤ α := by
  exact CamusQuartetStop.sequentialBudget p hp n α ha hm outside Y hnull edges compatible gain F he hF hc hcov report hreport

theorem coupledBias {Ω : Type*} [Fintype Ω] (p : Ω → ℝ) (hp : isLaw p)
    (X Y : Ω → Resolution) (η : ℝ)
    (herr : (∑ z, if X z ≠ Y z then p z else 0) ≤ η) (q r : Resolution) :
    |(∑ z, p z * ((if X z = q then 1 else 0) - (if X z = r then 1 else 0))) -
      ∑ z, p z * ((if Y z = q then 1 else 0) - (if Y z = r then 1 else 0))| ≤ 2 * η := by
  exact CamusQuartetStop.coupledBias p hp X Y η herr q r

theorem completeFilter {A : Type*} [Fintype A] {ℓ : ℕ}
    (law : Fin ℓ → (A → Resolution) → ℝ) (truth : A → Resolution → ℝ)
    (hlaw : ∀ j, isLaw (law j)) (htruth : ∀ a, isLaw (truth a)) (hℓ : 0 < ℓ)
    (ε η : ℝ) (hε : 0 < ε) (hη : 0 ≤ η)
    (herror : ∀ j a q r,
      |countGapMean (law j) a q r - (truth a q - truth a r)| ≤ 2 * η)
    (outside : Finset (A × Resolution))
    (strong : ∀ z ∈ population outside truth, 2 * ε + 4 * η < excess (truth z.1) z.2) :
    (∑ x : Fin ℓ → A → Resolution,
      if observed outside x (ε + 2 * η) ≠ population outside truth then
        ∏ j, law j (x j) else 0) ≤
    6 * (Fintype.card A : ℝ) * Real.exp (-(ℓ : ℝ) * ε^2 / 2) := by
  exact CamusQuartetStop.completeFilter law truth hlaw htruth hℓ ε η hε hη herror outside strong

theorem prefixFactor {A : Type*} {n : ℕ} (x : Fin n → A → Resolution)
    (a : A) (q r : Resolution) (hne : q ≠ r) (k : ℕ) :
    (∏ i : Fin n, if i.val < k then factor a q r (x i) else 1) =
      (3/2 : ℝ) ^ (univ.filter fun i : Fin n => i.val < k ∧ x i a = q).card *
      (1/2 : ℝ) ^ (univ.filter fun i : Fin n => i.val < k ∧ x i a = r).card := by
  exact CamusQuartetStop.prefixFactor x a q r hne k

theorem independentTriangle :
    let p : ℝ := 99/100
    let γ : ℝ := 3/4
    let y := p * (γ^2 * (99/100) + (1-γ)^2 * (99/200) + γ * (1-γ) * (3-1/2)) / 3
    let t : Resolution → ℝ := ![1-2*y, y, y]
    isLaw t ∧ t 0 = 48427/160000 ∧ t 1 = 111573/320000 ∧
    excess t 1 = 14719/320000 ∧ excess t 2 = 14719/320000 := by
  exact CamusQuartetStop.independentTriangle

theorem feasibleCover :
    ({(1,2),(4,9),(6,5)} : Finset Addition) ⊆ supportedEdges ∧
    plateauCompatible {(1,2),(4,9),(6,5)} ∧
    covers supportedGain {(1,2),(4,9),(6,5)} supported := by
  exact CamusQuartetStop.feasibleCover

theorem feasiblePlateau :
    scoreAt supportedEdges plateauCompatible supportedGain supported 0 = 0 ∧
    scoreAt supportedEdges plateauCompatible supportedGain supported 1 = 2 ∧
    scoreAt supportedEdges plateauCompatible supportedGain supported 2 = 2 ∧
    (∀ k : ℕ, 3 ≤ k → scoreAt supportedEdges plateauCompatible supportedGain supported k = 3) ∧
    coverBudget supportedEdges plateauCompatible supportedGain supported = (3 : WithTop ℕ) := by
  exact CamusQuartetStop.feasiblePlateau

end CamusQuartetStopChallenge
