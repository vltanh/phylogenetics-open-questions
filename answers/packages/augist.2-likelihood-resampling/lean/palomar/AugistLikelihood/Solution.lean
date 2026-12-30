module

public import AugistLikelihood.Main

set_option autoImplicit false

@[expose] public section
noncomputable section

namespace AugistLikelihoodChallenge
open AugistLikelihood
open Finset
open scoped Classical

theorem deathTransitionIntegral (rates : Finset ℕ) (coeff : ℕ → ℝ)
    (time rate : ℝ) (ht : 0 ≤ time) (hr : ∀ d ∈ rates, (d : ℝ) < rate) :
    (∫ u in 0..time,
      rate * Real.exp (-rate * u) *
        (∑ d ∈ rates, coeff d * Real.exp (-(d : ℝ) * (time-u)))) =
      ∑ d ∈ rates, (coeff d * rate / (rate - (d : ℝ))) *
        (Real.exp (-(d : ℝ) * time) - Real.exp (-rate * time)) := by
  exact AugistLikelihood.deathTransitionIntegral rates coeff time rate ht hr

theorem termBounds (i j d : ℕ) (c : ℚ) (hm : (d,c) ∈ countTerms i j) :
    pairs j ≤ d ∧ d ≤ pairs i := by
  exact AugistLikelihood.termBounds i j d c hm

theorem countRecursion (i j : ℕ) (t : ℝ) (ht : 0 ≤ t) (hj : j ≤ i) :
    countMass (Real.exp (-t)) (i+1) j =
    ∫ u in 0..t, (pairs (i+1):ℝ) * Real.exp (-(pairs (i+1):ℝ)*u) *
      countMass (Real.exp (-(t-u))) i j := by
  exact AugistLikelihood.countRecursion i j t ht hj

theorem countDiagonal (i : ℕ) (x : ℝ) :
    countMass x i i = x ^ pairs i := by
  exact AugistLikelihood.countDiagonal i x

theorem countRational (i j : ℕ) (x : ℚ) :
    RationalValue (countMass x i j) := by
  exact AugistLikelihood.countRational i j x

theorem countStochastic (i : ℕ) (x : ℝ) (hx : x ∈ Set.Icc (0:ℝ) 1) :
    (∀ j ≤ i, 0 ≤ countMass x i j) ∧
      (∑ j ∈ range (i+1), countMass x i j) = 1 := by
  exact AugistLikelihood.countStochastic i x hx

theorem rootCount (i j : ℕ) (hi : 0 < i) :
    countMass 0 i j = if j = 1 then 1 else 0 := by
  exact AugistLikelihood.rootCount i j hi

theorem branchConfigurationMass {Path : Type*} [Fintype Path]
    (countProbability : ℝ) (pathGivenCount : Path → ℝ) (reaches : Path → Prop) [DecidablePred reaches] :
    (∑ p, if reaches p then countProbability * pathGivenCount p else 0) =
      countProbability * (∑ p, if reaches p then pathGivenCount p else 0) := by
  exact AugistLikelihood.branchConfigurationMass countProbability pathGivenCount reaches

theorem mergeCard {N : Type*} [DecidableEq N]
    (parent : Parent N) (a p b : Finset N)
    (hp : p ∈ a.powersetCard 2) (hm : merge parent a p = some b) :
    b.card + 1 = a.card := by
  exact AugistLikelihood.mergeCard parent a p b hp hm

theorem pathCard {N : Type*} [DecidableEq N]
    (parent : Parent N) (n : ℕ) (a b : Finset N)
    (h : history parent n a b ≠ 0) :
    b.card + n = a.card := by
  exact AugistLikelihood.pathCard parent n a b h

theorem pathRange {N : Type*} [DecidableEq N]
    (parent : Parent N) (n : ℕ) (a : Finset N)
    (f : Finset N → ℝ) (hf : ∀ b, f b ∈ Set.Icc (0:ℝ) 1) :
    pathValue parent n a f ∈ Set.Icc (0:ℝ) 1 := by
  exact AugistLikelihood.pathRange parent n a f hf

theorem pathExpansion {N : Type*} [DecidableEq N] [Fintype N]
    (parent : Parent N) (n : ℕ) (a : Finset N)
    (f : Finset N → ℝ) :
    pathValue parent n a f = ∑ b, history parent n a b * f b := by
  exact AugistLikelihood.pathExpansion parent n a f

theorem forwardHistory {N : Type*} [DecidableEq N] [Fintype N]
    (parent : Parent N) (n : ℕ) (a b : Finset N) :
    history parent (n+1) a b =
    ∑ c, history parent n a c * history parent 1 c b := by
  exact AugistLikelihood.forwardHistory parent n a b

theorem branchValue {N : Type*} [DecidableEq N]
    (parent : Parent N) (x : ℝ) (a b : Finset N) :
    waitValue parent x a (fun c => atom c b) = branchMass parent x a b := by
  exact AugistLikelihood.branchValue parent x a b

theorem rootHistory {N : Type*} [DecidableEq N]
    (parent : Parent N) (a : Finset N) (root : N) :
    branchMass parent 0 a {root} =
    history parent (a.card-1) a {root} := by
  exact AugistLikelihood.rootHistory parent a root

theorem branchRange {N : Type*} [DecidableEq N]
    (parent : Parent N) (x : ℝ) (a : Finset N)
    (f : Finset N → ℝ) (hx : x ∈ Set.Icc (0:ℝ) 1)
    (hf : ∀ b, f b ∈ Set.Icc (0:ℝ) 1) :
    waitValue parent x a f ∈ Set.Icc (0:ℝ) 1 := by
  exact AugistLikelihood.branchRange parent x a f hx hf

theorem geneRange {N : Type*} [DecidableEq N]
    (parent : Parent N) (root : N) (tree : Population N)
    (ht : validRetention (· ∈ Set.Icc (0:ℝ) 1) tree) :
    geneProbability parent root tree ∈ Set.Icc (0:ℝ) 1 := by
  exact AugistLikelihood.geneRange parent root tree ht

theorem branchExpansion {N : Type*} [DecidableEq N] [Fintype N]
    (parent : Parent N) (x : ℝ) (a : Finset N)
    (f : Finset N → ℝ) :
    waitValue parent x a f = ∑ b, branchMass parent x a b * f b := by
  exact AugistLikelihood.branchExpansion parent x a f

theorem speciesTable {N : Type*} [DecidableEq N] [Fintype N]
    (parent : Parent N) (tree : Population N)
    (f : Finset N → ℝ) :
    enterValue parent tree f = ∑ b, table parent tree b * f b := by
  exact AugistLikelihood.speciesTable parent tree f

theorem speciesRoot {N : Type*} [DecidableEq N] [Fintype N]
    (parent : Parent N) (root : N) (tree : Population N) :
    geneProbability parent root tree =
    ∑ a, table parent tree a * history parent (a.card-1) a {root} := by
  exact AugistLikelihood.speciesRoot parent root tree

theorem topologyRational {N : Type*} [DecidableEq N]
    (parent : Parent N) (root : N) (tree : Population N)
    (ht : validRetention RationalValue tree) :
    RationalValue (geneProbability parent root tree) := by
  exact AugistLikelihood.topologyRational parent root tree ht

theorem tripletScore (x : ℝ) :
    geneProbability tripletGene 4 (tripletTree x 0 1 2) = 1 - 2*x/3 ∧
    geneProbability tripletGene 4 (tripletTree x 0 2 1) = x/3 := by
  exact AugistLikelihood.tripletScore x

theorem normalizeProduct {C : Type*} [Fintype C] [Nonempty C]
    (a b : C → ℝ) (ha : ∀ c, 0 ≤ a c) (hb : ∀ c, 0 ≤ b c) :
    normalize (multiply (normalize a) (normalize b)) =
      normalize (multiply a b) := by
  exact AugistLikelihood.normalizeProduct a b ha hb

theorem scaleWinners {C : Type*} [Fintype C] [Nonempty C] {T : Type*} [DecidableEq T]
    (label : C → T) (a : C → ℝ) (ha : ∀ i, 0 ≤ a i) :
    (0 < scorePeak (normalize a) ↔ 0 < scorePeak a) ∧
    winningTopologies label (normalize a) = winningTopologies label a := by
  exact AugistLikelihood.scaleWinners label a ha

theorem topologyTieMass {C T : Type*} [Fintype C] [Nonempty C] [Fintype T] [DecidableEq T]
    (label : C → T) (row : C → ℝ) (hpeak : 0 < scorePeak row) :
    (∑ t, tieWeight label row t) = 1 := by
  exact AugistLikelihood.topologyTieMass label row hpeak

theorem minimalState {C : Type*} [Fintype C] [Nonempty C] [DecidableEq C]
    (a b : C → ℝ) (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 ≤ b i) :
    normalize a = normalize b ↔ agrees a b := by
  exact AugistLikelihood.minimalState a b ha hb

theorem expectRegroup {C : Type*}
    {I : Type*} (s : Finset I) (q : I → ℝ) (v : I → C → ℝ)
    (f : (C → ℝ) → ℝ) :
    expectRows (regroup s q v) f = ∑ i ∈ s, q i * f (normalize (v i)) := by
  exact AugistLikelihood.expectRegroup s q v f

theorem expectProduct {C : Type*}
    (left right : Rows C) (f : (C → ℝ) → ℝ) :
    expectRows (convolve left right) f =
    expectRows left fun a => expectRows right fun b => f (normalize (multiply a b)) := by
  exact AugistLikelihood.expectProduct left right f

theorem groupedReplicateLaw {C G H : Type*} [Fintype C] [Nonempty C]
    [Fintype G] [Fintype H] (p : G → ℝ) (q : H → ℝ)
    (row : G → C → ℝ) (next : H → C → ℝ) (v : C → ℝ)
    (hr : ∀ g c, 0 ≤ row g c) (hn : ∀ h c, 0 ≤ next h c) :
    groupedDraw p q row next v = productDraw p q row next v := by
  exact AugistLikelihood.groupedReplicateLaw p q row next v hr hn

theorem replicateLaw {C : Type*} [Fintype C] [Nonempty C] {G : Type*} [Fintype G]
    (ls : List (Locus C G)) (f : (C → ℝ) → ℝ) :
    expectRows (compact ls) f = rawDraw ls (fun a => f (normalize a)) := by
  exact AugistLikelihood.replicateLaw ls f

theorem replicateMass {C : Type*} [Fintype C] [Nonempty C] {G : Type*} [Fintype G]
    (ls : List (Locus C G)) :
    (∑ a ∈ (compact ls).support, (compact ls).weight a) = 1 ∧
    ∀ f : (C → ℝ) → ℝ, (∀ a, 0 ≤ f a) → 0 ≤ expectRows (compact ls) f := by
  exact AugistLikelihood.replicateMass ls

theorem reportedMass {C : Type*} [Fintype C] [Nonempty C] {T : Type*} [DecidableEq T] [Fintype T]
    (label : C → T) (a : C → ℝ) :
    (∀ r, 0 ≤ reported label a r) ∧ (∑ r, reported label a r) = 1 := by
  exact AugistLikelihood.reportedMass label a

theorem winnerLaw {C : Type*} [Fintype C] [Nonempty C] {T : Type*} [DecidableEq T] {G : Type*} [Fintype G]
    (label : C → T) (ls : List (Locus C G)) (r : Option T) :
    expectRows (compact ls) (fun a => reported label a r) =
    rawDraw ls (fun a => reported label a r) := by
  exact AugistLikelihood.winnerLaw label ls r

theorem winnerMass {C : Type*} [Fintype C] [Nonempty C] {T : Type*} [DecidableEq T] [Fintype T] {G : Type*} [Fintype G]
    (label : C → T) (ls : List (Locus C G)) :
    (∀ r, 0 ≤ rawDraw ls (fun a => reported label a r)) ∧
    (∑ r, rawDraw ls (fun a => reported label a r)) = 1 := by
  exact AugistLikelihood.winnerMass label ls

theorem majorityCompatible {U : Type*} [Fintype U]
    (p : U → ℝ) (hp : ∀ u, 0 ≤ p u) (hs : (∑ u, p u) = 1)
    (a b : Finset U) (hd : Disjoint a b)
    (ha : 1/2 < ∑ u ∈ a, p u) : (∑ u ∈ b, p u) ≤ 1/2 := by
  exact AugistLikelihood.majorityCompatible p hp hs a b hd ha

theorem interimIdentity {I : Type*} [Fintype I] (prior target likelihood : I → ℝ) (z : ℝ)
    (hz : z ≠ 0) (hs : ∀ i, prior i = 0 → target i = 0) :
    (∑ i, target i * likelihood i) =
    z * ∑ i, (prior i * likelihood i / z) * (target i / prior i) := by
  exact AugistLikelihood.interimIdentity prior target likelihood z hz hs

theorem admissibleMixture {Ω I : Type*} [Fintype Ω]
    (features : I → Ω → ℝ) (q : I → ℝ) (lo hi cost : Ω → ℝ)
    (hl : admissible features q lo) (hu : admissible features q hi)
    (x : ℝ) (hx : x ∈ Set.Icc (∑ g, lo g * cost g) (∑ g, hi g * cost g)) :
    ∃ p, admissible features q p ∧ (∑ g, p g * cost g) = x := by
  exact AugistLikelihood.admissibleMixture features q lo hi cost hl hu x hx

theorem attainedInterval {Ω I : Type*} [Fintype Ω]
    (features : I → Ω → ℝ) (q : I → ℝ) (cost : Ω → ℝ)
    (p₀ : Ω → ℝ) (h : admissible features q p₀) :
    ∃ lo hi, admissible features q lo ∧ admissible features q hi ∧
    ∀ x, (∃ p, admissible features q p ∧ (∑ g, p g * cost g) = x) ↔
      x ∈ Set.Icc (∑ g, lo g * cost g) (∑ g, hi g * cost g) := by
  exact AugistLikelihood.attainedInterval features q cost p₀ h

theorem dualBounds {Ω I : Type*} [Fintype Ω] [Fintype I]
    (features : I → Ω → ℝ) (q : I → ℝ) (p cost : Ω → ℝ)
    (hp : admissible features q p) (a b : ℝ) (u v : I → ℝ)
    (hl : ∀ g, envelope features a u g ≤ cost g)
    (hu : ∀ g, cost g ≤ envelope features b v g) :
    (∑ g, p g * cost g) ∈ Set.Icc (expectedEnvelope q a u) (expectedEnvelope q b v) := by
  exact AugistLikelihood.dualBounds features q p cost hp a b u v hl hu

theorem majorityVote (x : ℝ) (hx : 0 < x) (hx' : x < 1) (g : Sample) :
    (2 ≤ countA g ↔ voteScore x g false < voteScore x g true) ∧
    (countA g < 2 ↔ voteScore x g true < voteScore x g false) := by
  exact AugistLikelihood.majorityVote x hx hx' g

theorem coupledMarginals :
    (∀ i : Fin 3,
      (∑ g : Fin 3 → Bool, if g i then alignedLaw g else 0) = 2/5 ∧
      (∑ g : Fin 3 → Bool, if g i then dispersedLaw g else 0) = 2/5) ∧
    (∑ g : Fin 3 → Bool, if 2 ≤ countA g then alignedLaw g else 0) = 2/5 ∧
    (∑ g : Fin 3 → Bool, if 2 ≤ countA g then dispersedLaw g else 0) = 3/5 := by
  exact AugistLikelihood.coupledMarginals

theorem independentMajority (p : ℝ) (hp : p ∈ Set.Icc (0:ℝ) 1) :
    admissible marginal (fun _ => p) (independentVotes p) ∧
    (∑ g, independentVotes p g * majority g) = 3*p^2 - 2*p^3 := by
  exact AugistLikelihood.independentMajority p hp

theorem layerWitness (p w : ℝ) (hw : w ∈ Set.Icc (0:ℝ) 1)
    (hs : 3*p-2*w ∈ Set.Icc (0:ℝ) 1) :
    admissible marginal (fun _ => p) (layerLaw p w) ∧
    (∑ g, layerLaw p w g * majority g) = w := by
  exact AugistLikelihood.layerWitness p w hw hs

theorem sharpMajority (p w : ℝ) :
    (∃ law, admissible marginal (fun _ => p) law ∧
      (∑ g, law g * majority g) = w) ↔
    max 0 ((3*p-1)/2) ≤ w ∧ w ≤ min 1 (3*p/2) := by
  exact AugistLikelihood.sharpMajority p w

end AugistLikelihoodChallenge
