module

public import RootBlob.Certificates
public import RootBlob.ProcessStar
public import RootBlob.ProcessSignal
public import RootBlob.Peel

set_option autoImplicit false

@[expose] public section
noncomputable section

namespace RootBlobChallenge
open RootBlob RootBlob.Coalescent RootBlob.Process RootBlob.Process.Network MeasureTheory
open scoped BigOperators

theorem route_preserves_good {E : Type*} [Fintype E] {K : Kernel E} {S : ℝ} {M : E → Weights E}
    (hK : Good S K) (hM : ∀ a, IsProbability (M a)) :
    Good S (Process.route M K) := by
  exact RootBlob.Process.Good.route hK hM

theorem resolve_estimates {E : Type*} [Fintype E] [DecidableEq E] {K : Kernel E} {S : ℝ}
    (h : Good S K) (z a b : E) (w : Weights E) :
    0 ≤ slice (resolve z K) a b w ∧
    ((∑ i, w i) = 0 →
      2 / 3 * S * w z ^ 2 ≤ slice (resolve z K) a b w ∧
      (w z = 0 → slice (resolve z K) a b w ≤ slice K a b w)) := by
  exact RootBlob.Process.resolve_estimates h z a b w

theorem wait_preserves_good {E : Type*} [Fintype E] [DecidableEq E] {K : Kernel E} {S : ℝ}
    (h : Good S K) {s : ℝ} (hs : 0 < s) (hs' : s ≤ 1) (z : E) :
    Good (s * S) (waitIn z s K) := by
  exact RootBlob.Process.Good.wait h hs hs' z

theorem good {E : Type*} [Fintype E] [DecidableEq E]
    (p : Plan E) : Good (Real.exp (-p.cost)) p.run := by
  exact RootBlob.Process.Plan.good p

theorem quartet_energy_identity {α : Type*} [Fintype α]
    (K : α → α → α → α → ℝ)
    (hK : QuartetLaws K) (μ ν : α → ℝ)
    (hμ : ∑ a, μ a = 1) (hν : ∑ a, ν a = 1) :
    quartetForm K μ μ ν ν - 1 / 3 = quartetForm K μ μ (ν - μ) (ν - μ) := by
  exact RootBlob.quartet_energy_identity K hK μ ν hμ hν

theorem separation {E : Type*} [Fintype E] [DecidableEq E] {g d : Weights E}
    (p : Plan E) (hg : IsProbability g) (hd : IsProbability d) :
    2 / 3 * Real.exp (-p.cost) * p.contrast g d ≤ quartetForm p.run g g d d - 1 / 3 := by
  exact RootBlob.Process.Plan.separation p hg hd

theorem equality_criterion {E : Type*} [Fintype E] [DecidableEq E] {g d : Weights E}
    (p : Plan E) (hg : IsProbability g) (hd : IsProbability d) :
    quartetForm p.run g g d d = 1 / 3 ↔ p.Balanced g d := by
  exact RootBlob.Process.Plan.equality_criterion p hg hd

theorem first_eq_wait {E : Type*} [DecidableEq E]
    (z : E) (t : ℝ) {K : Kernel E} (h : QuartetLaws K) :
    first z t K = waitIn z (Real.exp (-t)) K := by
  exact RootBlob.Process.first_eq_wait z t h

theorem raw_eq {E : Type*} [Fintype E] [DecidableEq E] {Ω : Type*} [MeasurableSpace Ω]
    (N : Network E Ω) (ω : Ω)
    : N.raw ω N.order = (N.walk ω N.order).run := by
  exact RootBlob.Process.Network.raw_eq N ω

theorem integrable_contrast {E : Type*} [Fintype E] [DecidableEq E] {Ω : Type*} [MeasurableSpace Ω]
    (N : Network E Ω) (μ : Measure Ω) [IsProbabilityMeasure μ]
    (u v : E) :
    Integrable (fun ω => (N.walk ω N.order).contrast (point u) (point v)) μ := by
  exact RootBlob.Process.Network.integrable_contrast N μ u v

theorem matching_bounds {E : Type*} [Fintype E] [DecidableEq E] {Ω : Type*} [MeasurableSpace Ω]
    (N : Network E Ω) (μ : Measure Ω) [IsProbabilityMeasure μ]
    (u v : E) :
    1 / 3 + 2 / 3 * Real.exp (-(N.order.map N.length).sum) *
      (∫ ω, (N.walk ω N.order).contrast (point u) (point v) ∂μ) ≤ N.matching μ u v ∧
    N.matching μ u v ≤ 1 - 2 * Real.exp (-(N.order.map N.length).sum) / 3 := by
  exact RootBlob.Process.Network.matching_bounds N μ u v

theorem matching_interval {E : Type*} [Fintype E] [DecidableEq E] {Ω : Type*} [MeasurableSpace Ω]
    (N : Network E Ω) (μ : Measure Ω) [IsProbabilityMeasure μ]
    (u v : E) : 1 / 3 ≤ N.matching μ u v ∧ N.matching μ u v < 1 := by
  exact RootBlob.Process.Network.matching_interval N μ u v

theorem matching_criterion {E : Type*} [Fintype E] [DecidableEq E] {Ω : Type*} [MeasurableSpace Ω]
    (N : Network E Ω) (μ : Measure Ω) [IsProbabilityMeasure μ]
    (u v : E) :
    N.matching μ u v = 1 / 3 ↔
      ∀ᵐ ω ∂μ, (N.walk ω N.order).Balanced (point u) (point v) := by
  exact RootBlob.Process.Network.matching_criterion N μ u v

theorem discordant {E : Type*} [Fintype E] [DecidableEq E] {Ω : Type*} [MeasurableSpace Ω]
    (N : Network E Ω) (μ : Measure Ω) [IsProbabilityMeasure μ]
    (u v : E) :
    (∫ ω, N.raw ω N.order u v u v ∂μ) = (1 - N.matching μ u v) / 2 ∧
    (∫ ω, N.raw ω N.order u v v u ∂μ) = (1 - N.matching μ u v) / 2 := by
  exact RootBlob.Process.Network.discordant N μ u v

theorem switching_criterion {E : Type*} [Fintype E] [DecidableEq E] {Ω : Type*} [MeasurableSpace Ω]
    (N : Network E Ω) (μ : Measure Ω) [IsProbabilityMeasure μ]
    (A : E → E → Prop) (hs : N.Supports μ A) (u v : E) :
    N.matching μ u v = 1 / 3 ↔ ∀ σ : E → E, (∀ z, A z (σ z)) →
      sameVisits N.length σ N.order u v := by
  exact RootBlob.Process.Network.switching_criterion N μ A hs u v

theorem stemmed_bounds {E : Type*} [Fintype E] [DecidableEq E] {Ω : Type*} [MeasurableSpace Ω]
    (N : Network E Ω) (μ : Measure Ω) [IsProbabilityMeasure μ]
    {u v : E} (huv : u ≠ v) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    1 - 2 / 3 * Real.exp (-(a + b)) ≤ N.stemmed μ u v a b ∧
    N.stemmed μ u v a b < 1 ∧
    (N.stemmed μ u v a b = 1 / 3 ↔ a = 0 ∧ b = 0 ∧
      ∀ᵐ ω ∂μ, (N.walk ω N.order).Balanced (point u) (point v)) := by
  exact RootBlob.Process.Network.stemmed_bounds N μ huv ha hb

theorem effective_bounds {E : Type*} [Fintype E] [DecidableEq E] {Ω : Type*} [MeasurableSpace Ω]
    (N : Network E Ω) (μ : Measure Ω) [IsProbabilityMeasure μ]
    (u v : E) :
    0 ≤ effective (N.matching μ u v) ∧
    effective (N.matching μ u v) ≤ (N.order.map N.length).sum ∧
    ∀ t : ℝ, 1 - 2 / 3 * Real.exp (-t) = N.matching μ u v ↔
      t = effective (N.matching μ u v) := by
  exact RootBlob.Process.Network.effective_bounds N μ u v

theorem effective_stemmed {E : Type*} [Fintype E] [DecidableEq E] {Ω : Type*} [MeasurableSpace Ω]
    (N : Network E Ω) (μ : Measure Ω) [IsProbabilityMeasure μ]
    {u v : E} (huv : u ≠ v) (a b : ℝ) :
    effective (N.stemmed μ u v a b) = a + b + effective (N.matching μ u v) := by
  exact RootBlob.Process.Network.effective_stemmed N μ huv a b

theorem decomposition (x : Peel) (h : ¬x.HasCycle) :
    0 < x.survival ∧ x.survival + ∑ i, x.weight i = 1 ∧
    ∀ i, x.cf i = x.survival / 3 + x.weight i := by
  exact RootBlob.Process.Peel.decomposition x h

theorem positive_iff (x : Peel) (i : Topology) : 0 < x.weight i ↔ x.Positive i := by
  exact RootBlob.Process.Peel.positive_iff x i

theorem missing_minimal (x : Peel) (h : ¬x.HasCycle) (i j : Topology) (hj : ¬x.Displays j) :
    x.cf j ≤ x.cf i ∧ (x.cf j < x.cf i ↔ x.Positive i) := by
  exact RootBlob.Process.Peel.missing_minimal x h i j hj

theorem anomaly_requires_cycle {A : Type*} (r : Reductions A)
    (hr : r.TreeHybridRules) (a : A) (i j : Topology) (hi : r.displays a i) (hj : ¬r.displays a j)
    (hq : r.score a i < r.score a j) : r.containsCycle a := by
  exact RootBlob.Process.Reductions.anomaly_requires_cycle r hr a i j hi hj hq

theorem funnel {E : Type*} [Fintype E] [DecidableEq E] {g d : Weights E}
    (p q : Plan E) (hg : IsProbability g) (hd : IsProbability d)
    (he : p.Exclusive g d) :
    quartetForm q.run (p.exitLaw g) (p.exitLaw g) (p.exitLaw d) (p.exitLaw d) ≤
      quartetForm (p.append q).run g g d d := by
  exact RootBlob.Process.Plan.funnel p q hg hd he

section
variable {ι : Type*} [Fintype ι]
theorem allocationCF_eq_starCF (r g d : ι → ℝ)
    (hg : ∑ i, g i = 1) (hd : ∑ i, d i = 1) :
    allocationCF r g d = starCF r g d := by
  exact RootBlob.allocationCF_eq_starCF r g d hg hd
end

theorem star_allocation {E : Type*} [Fintype E] [DecidableEq E] {g d : Weights E}
    (t : E → ℝ) (ht : ∀ i, 0 ≤ t i) (l : List E)
    (hl : l.Nodup) (hall : ∀ i, i ∈ l) (hg : IsProbability g) (hd : IsProbability d) :
    quartetForm (Plan.star t ht l).run g g d d =
      allocationCF (fun i => 1 - Real.exp (-t i)) g d := by
  exact RootBlob.Process.star_allocation t ht l hl hall hg hd

theorem funnel_star {E : Type*} [Fintype E] [DecidableEq E] {g d : Weights E}
    (p : Plan E) (t : E → ℝ) (ht : ∀ i, 0 ≤ t i)
    (l : List E) (hl : l.Nodup) (hall : ∀ i, i ∈ l)
    (hg : IsProbability g) (hd : IsProbability d) (he : p.Exclusive g d) :
    starCF (fun i => 1 - Real.exp (-t i)) (p.exitLaw g) (p.exitLaw d) ≤
      quartetForm (p.append (Plan.star t ht l)).run g g d d := by
  exact RootBlob.Process.funnel_star p t ht l hl hall hg hd he

section
variable {ι : Type*} [Fintype ι]
theorem certificate_identity (r g d : ι → ℝ) :
    starCF r g d - 1 / 3 = (2 / 3) *
      ((1 - selfMoment r g) * energy r g d +
        (crossMoment r g d - selfMoment r g) ^ 2) := by
  exact RootBlob.certificate_identity r g d
end

section
variable {ι : Type*} [Fintype ι]
theorem allocationCF_nonanomalous (r g d : ι → ℝ) (hr0 : ∀ i, 0 ≤ r i)
    (hr1 : ∀ i, r i ≤ 1) (hg : probabilityVector g) (hd : probabilityVector d) :
    1 / 3 ≤ allocationCF r g d := by
  exact RootBlob.allocationCF_nonanomalous r g d hr0 hr1 hg hd
end

section
variable {ι : Type*} [Fintype ι]
theorem starCF_lower_bound (r g d : ι → ℝ) :
    1 / 3 + (2 / 3) * (1 - selfMoment r g) * energy r g d ≤ starCF r g d := by
  exact RootBlob.starCF_lower_bound r g d
end

section
variable {ι : Type*} [Fintype ι]
theorem starCF_strict (r g d : ι → ℝ)
    (hA : selfMoment r g < 1) (hL : 0 < energy r g d) :
    1 / 3 < starCF r g d := by
  exact RootBlob.starCF_strict r g d hA hL
end

section
variable {ι : Type*} [Fintype ι]
theorem identical_exits (r g : ι → ℝ) : starCF r g g = 1 / 3 := by
  exact RootBlob.identical_exits r g
end

theorem mixture_nonanomalous {κ : Type*} [Fintype κ] (w q : κ → ℝ)
    (hw : probabilityVector w) (hq : ∀ k, 1 / 3 ≤ q k) :
    1 / 3 ≤ ∑ k, w k * q k := by
  exact RootBlob.mixture_nonanomalous w q hw hq

theorem coupling_monotone {κ : Type*} [Fintype κ] (w base target : κ → ℝ)
    (hw : ∀ k, 0 ≤ w k) (h : ∀ k, base k ≤ target k) :
    (∑ k, w k * base k) ≤ ∑ k, w k * target k := by
  exact RootBlob.coupling_monotone w base target hw h

theorem single_edge_average {E : Type*} [Fintype E] [DecidableEq E]
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (g d : Ω → Weights E) (z : E) (r ρ : ℝ)
    (t : E → ℝ) (ht : ∀ i, 0 ≤ t i) (l : List E) (hl : l.Nodup) (hall : ∀ i, i ∈ l)
    (hr : ∀ i, 1 - Real.exp (-t i) = if i = z then r else 0)
    (pg : ∀ ω, IsProbability (g ω)) (pd : ∀ ω, IsProbability (d ω))
    (hg : Integrable (fun ω => g ω z ^ 2) μ) (hd : Integrable (fun ω => d ω z ^ 2) μ)
    (hc : Integrable (fun ω => g ω z * d ω z) μ)
    (eg : (∫ ω, g ω z ^ 2 ∂μ) = (1 + ρ) / 4) (ed : (∫ ω, d ω z ^ 2 ∂μ) = (1 + ρ) / 4)
    (ec : (∫ ω, g ω z * d ω z ∂μ) = 1 / 4) :
    (∫ ω, quartetForm (Plan.star t ht l).run (g ω) (g ω) (d ω) (d ω) ∂μ) =
      1 / 3 + r * ρ / 3 := by
  exact RootBlob.Process.single_edge_average μ g d z r ρ t ht l hl hall hr pg pd hg hd hc eg ed ec

theorem quartet_laws (T : BinaryTree) : QuartetLaws (BinaryTree.quartet T) := by
  exact RootBlob.BinaryTree.quartet_laws T

theorem quartet_psd (T : BinaryTree) : KernelPSD (BinaryTree.quartet T) := by
  exact RootBlob.BinaryTree.quartet_psd T

theorem quartet_slice_positive (T : BinaryTree) (a b : T.Leaves) (w : T.Leaves → ℝ) :
    0 ≤ ∑ c, ∑ d, w c * w d * T.quartet a b c d := by
  exact RootBlob.quartet_slice_positive T a b w

theorem quartet_energy (T : BinaryTree) (μ ν : T.Leaves → ℝ)
    (hμ : ∑ a, μ a = 1) (hν : ∑ a, ν a = 1) :
    quartetForm T.quartet μ μ ν ν - 1 / 3 =
      quartetForm T.quartet μ μ (ν - μ) (ν - μ) := by
  exact RootBlob.quartet_energy T μ ν hμ hν

theorem paired_sampling_bound {α : Type*} [Fintype α]
    (K : α → α → α → α → ℝ)
    (hK : QuartetLaws K) (hpsd : KernelPSD K) (μ ν : α → ℝ)
    (hμ : IsProbability μ) (hν : IsProbability ν) :
    1 / 3 ≤ quartetForm K μ μ ν ν := by
  exact RootBlob.paired_sampling_bound K hK hpsd μ ν hμ hν

theorem paired_sampling (T : BinaryTree) (μ ν : T.Leaves → ℝ)
    (hμ : IsProbability μ) (hν : IsProbability ν) :
    1 / 3 ≤ quartetForm T.quartet μ μ ν ν := by
  exact RootBlob.paired_sampling T μ ν hμ hν

theorem finite_sampling_identity {m : ℕ} (hm : 0 < m)
    (K : Sample m → Sample m → Sample m → Sample m → ℝ) (q : ℝ)
    (hq : ∀ i j k l : Fin m,
      K (Sum.inl i) (Sum.inl j) (Sum.inr k) (Sum.inr l) =
        if i = j ∨ k = l then 1 else q) :
    quartetForm K (firstPopulation m) (firstPopulation m)
      (secondPopulation m) (secondPopulation m) =
        (2 / m - 1 / (m : ℝ) ^ 2) + (1 - 1 / m) ^ 2 * q := by
  exact RootBlob.finite_sampling_identity hm K q hq

theorem projective_finite_bound
    (K : (m : ℕ) → Sample m → Sample m → Sample m → Sample m → ℝ)
    (q : ℝ) (hlaws : ∀ m, 2 ≤ m → QuartetLaws (K m)) (hpsd : ∀ m, 2 ≤ m → KernelPSD (K m))
    (hclone : ∀ m, 2 ≤ m → CloneLaw (K m)) (hconsistent : PairConsistent K q)
    {m : ℕ} (hm : 2 ≤ m) :
    1 / 3 ≤ (2 / m - 1 / (m : ℝ) ^ 2) + (1 - 1 / m) ^ 2 * q := by
  exact RootBlob.projective_finite_bound K q hlaws hpsd hclone hconsistent hm

theorem two_population_matching_bound (G : GenealogyFamily) (q : ℝ)
    (hconsistent : PairConsistent (familyKernel G) q) : 1 / 3 ≤ q := by
  exact RootBlob.two_population_matching_bound G q hconsistent

theorem genealogy_stem_bound (G : GenealogyFamily) (q s : ℝ)
    (hconsistent : PairConsistent (familyKernel G) q) (hs : 0 ≤ s) :
    1 - 2 * s / 3 ≤ (1 - s) + s * q := by
  exact RootBlob.genealogy_stem_bound G q s hconsistent hs

theorem genealogy_stem_strict (G : GenealogyFamily) (q s : ℝ)
    (hconsistent : PairConsistent (familyKernel G) q)
    (hs : 0 ≤ s) (hs1 : s < 1) : 1 / 3 < (1 - s) + s * q := by
  exact RootBlob.genealogy_stem_strict G q s hconsistent hs hs1

theorem matching_dominates_equal_alternatives (p r : ℝ)
    (hp : 1 / 3 ≤ p) (htotal : p + r + r = 1) : r ≤ p := by
  exact RootBlob.matching_dominates_equal_alternatives p r hp htotal

theorem pair_clock_restriction {α : Type} (keep : α → Bool)
    (test : List (RootBlob.Coalescent.Tree α) → ℝ)
    (hperm : ∀ xs ys, xs.Perm ys → test xs = test ys)
    (forest : List (RootBlob.Coalescent.Tree α)) :
    forestPrune keep (forestPrune keep forest) = forestPrune keep forest ∧
    2 * (pairPicks forest).length = forest.length * (forest.length - 1) ∧
    (pairPicks forest).filterMap (projectPair (prune keep)) =
      pairPicks (forestPrune keep forest) ∧
    generator (fun xs => test (forestPrune keep xs)) forest =
      generator test (forestPrune keep forest) := by
  exact RootBlob.pair_clock_restriction keep test hperm forest

theorem conditional_parental_routing {P α : Type} [Fintype P] (p : ProbabilityVector P)
    (keep : α → Bool) (forest : List (RootBlob.Coalescent.Tree α)) (test : List (P × RootBlob.Coalescent.Tree α) → ℝ) :
    routingMean p forest (fun routed => test (pruneRouting keep routed)) =
      routingMean p (forestPrune keep forest) test := by
  exact RootBlob.conditional_parental_routing p keep forest test

theorem finite_latent_parental_routing {H P α : Type} [Fintype H] [Fintype P]
    (latent : ProbabilityVector H) (parent : H → ProbabilityVector P)
    (keep : α → Bool) (forest : List (RootBlob.Coalescent.Tree α)) (test : List (P × RootBlob.Coalescent.Tree α) → ℝ) :
    mixtureRoutingMean latent parent forest (fun routed => test (pruneRouting keep routed)) =
      mixtureRoutingMean latent parent (forestPrune keep forest) test := by
  exact RootBlob.finite_latent_parental_routing latent parent keep forest test

theorem finite_clock_histories {α : Type} (N k : Nat) (keep : α → Bool)
    (event : List (RootBlob.Coalescent.Tree α) → Bool)
    (hperm : ∀ xs ys, xs.Perm ys → event xs = event ys)
    (forest : List (RootBlob.Coalescent.Tree α)) (hforest : forest.length ≤ N) :
    (clockOutcomes N k forest).length = (N * (N - 1)) ^ k ∧
    (∀ next ∈ clockOutcomes N k forest, next.length ≤ N) ∧
    (clockOutcomes N k forest).countP (fun xs => event (forestPrune keep xs)) =
      (clockOutcomes N k (forestPrune keep forest)).countP event := by
  exact RootBlob.finite_clock_histories N k keep event hperm forest hforest

theorem clockProbability_pruning {α : Type} (N k : Nat) (keep : α → Bool)
    (event : List (Coalescent.Tree α) → Bool)
    (hperm : ∀ xs ys, xs.Perm ys → event xs = event ys)
    (forest : List (Coalescent.Tree α)) (hforest : forest.length ≤ N) :
    clockProbability N k (fun xs => event (forestPrune keep xs)) forest =
      clockProbability N k event (forestPrune keep forest) := by
  exact RootBlob.Coalescent.clockProbability_pruning N k keep event hperm forest hforest

theorem clockProbability_le_one {α : Type} (N k : Nat) (hN : 2 ≤ N)
    (event : List (Coalescent.Tree α) → Bool) (forest : List (Coalescent.Tree α))
    (hforest : forest.length ≤ N) : clockProbability N k event forest ≤ 1 := by
  exact RootBlob.Coalescent.clockProbability_le_one N k hN event forest hforest

theorem finite_clock_probability_pruning {α : Type} (N k : Nat) (hN : 2 ≤ N)
    (keep : α → Bool) (event : List (RootBlob.Coalescent.Tree α) → Bool)
    (hperm : ∀ xs ys, xs.Perm ys → event xs = event ys)
    (forest : List (RootBlob.Coalescent.Tree α)) (hforest : forest.length ≤ N) :
    0 ≤ clockProbability N k event forest ∧ clockProbability N k event forest ≤ 1 ∧
    clockProbability N k (fun xs => event (forestPrune keep xs)) forest =
      clockProbability N k event (forestPrune keep forest) := by
  exact RootBlob.finite_clock_probability_pruning N k hN keep event hperm forest hforest

theorem poissonClockWeight_hasSum (N : Nat) (t : ℝ) (ht : 0 ≤ t) :
    HasSum (poissonClockWeight N t) 1 := by
  exact RootBlob.Coalescent.poissonClockWeight_hasSum N t ht

theorem poisson_clock_weights (N : Nat) (t : ℝ) (ht : 0 ≤ t) :
    (∀ k, 0 ≤ poissonClockWeight N t k) ∧ HasSum (poissonClockWeight N t) 1 := by
  exact RootBlob.poisson_clock_weights N t ht

theorem poissonClockProbability_summable {α : Type} (N : Nat) (hN : 2 ≤ N)
    (t : ℝ) (ht : 0 ≤ t) (event : List (Coalescent.Tree α) → Bool)
    (forest : List (Coalescent.Tree α)) (hforest : forest.length ≤ N) :
    Summable (fun k => poissonClockWeight N t k * clockProbability N k event forest) := by
  exact RootBlob.Coalescent.poissonClockProbability_summable N hN t ht event forest hforest

theorem poisson_clock_probability {α : Type} (N : Nat) (hN : 2 ≤ N)
    (t : ℝ) (ht : 0 ≤ t) (event : List (RootBlob.Coalescent.Tree α) → Bool)
    (forest : List (RootBlob.Coalescent.Tree α)) (hforest : forest.length ≤ N) :
    Summable (fun k => poissonClockWeight N t k * clockProbability N k event forest) ∧
    0 ≤ poissonClockProbability N t event forest ∧
    poissonClockProbability N t event forest ≤ 1 := by
  exact RootBlob.poisson_clock_probability N hN t ht event forest hforest

theorem poissonClockProbability_pruning {α : Type} (N : Nat) (t : ℝ)
    (keep : α → Bool) (event : List (Coalescent.Tree α) → Bool)
    (hperm : ∀ xs ys, xs.Perm ys → event xs = event ys)
    (forest : List (Coalescent.Tree α)) (hforest : forest.length ≤ N) :
    poissonClockProbability N t (fun xs => event (forestPrune keep xs)) forest =
      poissonClockProbability N t event (forestPrune keep forest) := by
  exact RootBlob.Coalescent.poissonClockProbability_pruning N t keep event hperm forest hforest

theorem poisson_clock_pruning {α : Type} (N : Nat) (_hN : 2 ≤ N)
    (t : ℝ) (_ht : 0 ≤ t) (keep : α → Bool) (event : List (RootBlob.Coalescent.Tree α) → Bool)
    (hperm : ∀ xs ys, xs.Perm ys → event xs = event ys)
    (forest : List (RootBlob.Coalescent.Tree α)) (hforest : forest.length ≤ N) :
    poissonClockProbability N t (fun xs => event (forestPrune keep xs)) forest =
      poissonClockProbability N t event (forestPrune keep forest) := by
  exact RootBlob.poisson_clock_pruning N _hN t _ht keep event hperm forest hforest

theorem capacity_independent {α : Type}
    (N M : ℕ) (hN : 2 ≤ N) (hM : 2 ≤ M)
    (t : ℝ) (ht : 0 ≤ t) (event : List (Coalescent.Tree α) → Bool) (forest : List (Coalescent.Tree α))
    (hf : forest.length ≤ N) (hf' : forest.length ≤ M) :
    poissonClockProbability N t event forest = poissonClockProbability M t event forest := by
  exact RootBlob.Coalescent.capacity_independent N M hN hM t ht event forest hf hf'

theorem poisson_pruning_any_capacity {α : Type}
    (N M : ℕ) (hN : 2 ≤ N) (hM : 2 ≤ M)
    (t : ℝ) (ht : 0 ≤ t) (keep : α → Bool) (event : List (Coalescent.Tree α) → Bool)
    (hperm : ∀ xs ys, xs.Perm ys → event xs = event ys)
    (forest : List (Coalescent.Tree α)) (hf : forest.length ≤ N) (hf' : (forestPrune keep forest).length ≤ M) :
    poissonClockProbability N t (fun xs => event (forestPrune keep xs)) forest =
      poissonClockProbability M t event (forestPrune keep forest) := by
  exact RootBlob.Coalescent.poisson_pruning_any_capacity N M hN hM t ht keep event hperm forest hf hf'

end RootBlobChallenge
