module
public import CamusQuartetStop.Main
public section

namespace CamusQuartetStopChallenge
open CamusQuartetStop Finset Filter Topology
open scoped Classical

section
theorem msc_excess {State : Type*} [Fintype State] (w length : State → ℝ)
    (display : State → Resolution) (hw : isLaw w)
    (hpos : ∀ s, 0 < w s ∧ 0 < length s)
    (hmissing : ∃ q : Resolution, ∀ s, display s ≠ q) (q : Resolution) :
    excess (mixture w length display) q =
      ∑ s, w s * (if display s = q then 1 - Real.exp (-length s) else 0) ∧
    (0 < excess (mixture w length display) q ↔ ∃ s, display s = q) :=
  CamusQuartetStop.msc_excess w length display hw hpos hmissing q
end

section
theorem hidden_gall {Ω : Type*} (joined separate : Ω → ℝ)
    («λ» x y : ℝ) («hλ» : 0 < «λ» ∧ «λ» < 1) (hx : 0 < x) (hy : 0 < y) :
    ∃ stem : ℝ, 0 < stem ∧
      ∀ ω, (1 - «λ») * stemLaw joined separate (Real.exp (-x)) ω +
            «λ» * stemLaw joined separate (Real.exp (-(x+y))) ω =
          stemLaw joined separate (Real.exp (-stem)) ω :=
  CamusQuartetStop.hidden_gall joined separate «λ» x y «hλ» hx hy
end

section
theorem simultaneous_filter {A : Type*} [Fintype A] {ℓ : ℕ}
    (law : Fin ℓ → (A → Resolution) → ℝ) (truth : A → Resolution → ℝ)
    (hlaw : ∀ j, isLaw (law j)) (htruth : ∀ a, isLaw (truth a)) (hℓ : 0 < ℓ)
    (ε η : ℝ) (hε : 0 < ε) (hη : 0 ≤ η)
    (herror : ∀ j a q r,
      |countGapMean (law j) a q r - (truth a q - truth a r)| ≤ 2 * η) :
    simultaneousFailure law truth ε η ≤
      6 * (Fintype.card A : ℝ) * Real.exp (-(ℓ : ℝ) * ε^2 / 2) :=
  CamusQuartetStop.simultaneous_filter law truth hlaw htruth hℓ ε η hε hη herror
end

section
theorem lower_bound_and_saturation {E Q : Type*} [DecidableEq E] [DecidableEq Q]
    (edges : Finset E) (compatible : Finset E → Prop) [DecidablePred compatible]
    (gain : E → Finset Q) (certified trueGain : Finset Q)
    (hempty : compatible ∅) (hsub : certified ⊆ trueGain) (F : Finset E)
    (hF : F ⊆ edges) (hcompatible : compatible F) (hcovers : covers gain F trueGain) :
    coverBudget edges compatible gain certified ≤ coverBudget edges compatible gain trueGain ∧
    coverBudget edges compatible gain trueGain ≤ F.card ∧
    (∀ k : ℕ, coverBudget edges compatible gain certified ≤ k ↔
      scoreAt edges compatible gain certified k = certified.card) :=
  CamusQuartetStop.lower_bound_and_saturation edges compatible gain certified trueGain hempty hsub F hF hcompatible hcovers
end

section
theorem packing_lower_bound {E Q : Type*} [DecidableEq E] [DecidableEq Q]
    (edges : Finset E) (compatible : Finset E → Prop) [DecidablePred compatible]
    (gain : E → Finset Q) (certified witness : Finset Q) (hw : witness ⊆ certified)
    (hdisjoint : ∀ q ∈ witness, ∀ r ∈ witness, q ≠ r →
      Disjoint (support edges gain q) (support edges gain r)) :
    (witness.card : WithTop ℕ) ≤ coverBudget edges compatible gain certified :=
  CamusQuartetStop.packing_lower_bound edges compatible gain certified witness hw hdisjoint
end

section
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
    Disjoint (support edges gain q) (support edges gain r) :=
  CamusQuartetStop.clade_witness_separation edges gain clade recipient tips family hlaminar hclade hrecipient hchanged q r hdisjoint
end

section
theorem productiveFacts (e : Addition) (he : e ∈ plateauEdges) :
    (plateauGain e).card ≤ 2 ∧ (∃ i ∈ cyclePath e, 9 ≤ i.val ∧ i.val ≤ 13) ∧
    (1 < (plateauGain e).card → ∀ i : Fin 16, 9 ≤ i.val → i.val ≤ 13 → i ∈ cyclePath e) ∧
    (∀ i ∈ cyclePath e, i.val ≤ 14) ∧
    2 ≤ (cyclePath e).card ∧ (∀ i ∈ cyclePath e, 8 ≤ i.val) :=
  CamusQuartetStop.productiveFacts e he
end

section
theorem productiveTriple :
    ({(1,2),(4,9),(6,5)} : Finset Addition) ⊆ plateauEdges ∧
    plateauCompatible {(1,2),(4,9),(6,5)} ∧
    (gainUnion plateauGain {(1,2),(4,9),(6,5)} ∩ targets).card = 3 :=
  CamusQuartetStop.productiveTriple
end

section
theorem productiveDouble :
    ((0,7) : Addition) ∈ plateauEdges ∧ (plateauGain (0,7) ∩ targets).card = 2 :=
  CamusQuartetStop.productiveDouble
end

section
theorem pathLimit (F : Finset Addition) (hs : F ⊆ plateauEdges) (hc : plateauCompatible F) :
    F.card ≤ 3 :=
  CamusQuartetStop.pathLimit F hs hc
end

section
theorem plateauLimit (k : ℕ) (hk : 3 ≤ k) :
    scoreAt plateauEdges plateauCompatible plateauGain targets k = 3 :=
  CamusQuartetStop.plateauLimit k hk
end

section
theorem caterpillar_plateau :
    scoreAt plateauEdges plateauCompatible plateauGain targets 0 = 0 ∧
    scoreAt plateauEdges plateauCompatible plateauGain targets 1 = 2 ∧
    scoreAt plateauEdges plateauCompatible plateauGain targets 2 = 2 ∧
    scoreAt plateauEdges plateauCompatible plateauGain targets 3 = 3 :=
  CamusQuartetStop.caterpillar_plateau
end

section
theorem overlap {Ω : Type*} [Fintype Ω] (p r : Ω → ℝ) (hp : isLaw p) (hr : isLaw r) :
    ∑ i, min (p i) (r i) = 1 - totalVariation p r :=
  CamusQuartetStop.overlap p r hp hr
end

section
theorem normalized {Ω : Type*} [Fintype Ω] (ℓ : ℕ) (p : Ω → ℝ)
    (hp : isLaw p) : isLaw (productLaw ℓ p) :=
  CamusQuartetStop.normalized ℓ p hp
end

section
theorem productsTV {Ω : Type*} [Fintype Ω] (p r : Ω → ℝ) (hp : isLaw p) (hr : isLaw r)
    (ℓ : ℕ) : totalVariation (productLaw ℓ p) (productLaw ℓ r) ≤
      1 - (1 - totalVariation p r)^ℓ :=
  CamusQuartetStop.productsTV p r hp hr ℓ
end

section
theorem weightedTV {Ω : Type*} [Fintype Ω] (base altered : Ω → ℝ)
    (hbase : isLaw base) (halt : isLaw altered) (w : ℝ)
    (hw : 0 ≤ w ∧ w ≤ 1) (ℓ : ℕ) :
    totalVariation (productLaw ℓ (fun i => (1-w) * base i + w * altered i)) (productLaw ℓ base)
      ≤ 1 - (1 - w * totalVariation altered base)^ℓ :=
  CamusQuartetStop.weightedTV base altered hbase halt w hw ℓ
end

section
theorem rare_reticulation {Ω : Type*} [Fintype Ω] (base altered : Ω → ℝ)
    (hbase : isLaw base) (halt : isLaw altered) («λ» : ℝ)
    («hλ» : 0 ≤ «λ» ∧ «λ» ≤ 1) (ℓ : ℕ) :
    totalVariation
      (productLaw ℓ (fun ω => (1-«λ») * base ω + «λ» * altered ω))
      (productLaw ℓ base) ≤ 1 - (1 - «λ»)^ℓ :=
  CamusQuartetStop.rare_reticulation base altered hbase halt «λ» «hλ» ℓ
end

section
theorem testLimit {Ω : Type*} [Fintype Ω] (base altered : Ω → ℝ)
    (hbase : isLaw base) (halt : isLaw altered) (w : ℝ)
    (hw : 0 ≤ w ∧ w ≤ 1) (ℓ : ℕ) (test : (Fin ℓ → Ω) → ℝ)
    (ht : ∀ x, 0 ≤ test x ∧ test x ≤ 1) :
    (1 - w * totalVariation altered base)^ℓ ≤
      (∑ x, productLaw ℓ base x * test x) +
      (∑ x, productLaw ℓ (fun i => (1-w) * base i + w * altered i) x * (1 - test x)) :=
  CamusQuartetStop.testLimit base altered hbase halt w hw ℓ test ht
end

section
theorem localBudget {A : Type*} [Fintype A] [DecidableEq A] (S : Finset (A × Bool)) :
    coverBudget univ separated (fun e : A × Bool => {e}) S =
      if separated S then (S.card : WithTop ℕ) else ⊤ :=
  CamusQuartetStop.localBudget S
end

section
theorem allSites {Ω : Type*} [Fintype Ω] (p : Ω → ℝ) (success : Ω → Prop)
    [DecidablePred success] (m : ℕ) :
    (∑ x : Fin m → Ω, if ∀ a, success (x a) then productLaw m p x else 0) =
      (∑ i, if success i then p i else 0)^m :=
  CamusQuartetStop.allSites p success m
end

section
theorem graftLaw (g : ℝ) (q : Resolution) :
    (1-g) * mscMass (Real.log (10/3)) 0 q + g * mscMass (Real.log (10/3)) 1 q =
      ![4/5 - 7*g/10, 1/10 + 7*g/10, 1/10] q :=
  CamusQuartetStop.graftLaw g q
end

section
theorem radiusLevel (m ℓ : ℕ) (hm : 0 < m) (hℓ : 0 < ℓ)
    (α : ℝ) (ha : 0 < α) (ha' : α < 1) :
    0 < radius m ℓ α ∧ 6 * (m : ℝ) * Real.exp (-(ℓ : ℝ) * radius m ℓ α ^ 2 / 2) = α :=
  CamusQuartetStop.radiusLevel m ℓ hm hℓ α ha ha'
end

section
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
      then 0 else ∏ j, law j (x j)) ≤ α :=
  CamusQuartetStop.confidence law truth hlaw htruth hm hℓ α η ha ha' hη herror edges compatible gain outside witness F he hF hc hcov hw hstrong hdis
end

end CamusQuartetStopChallenge
