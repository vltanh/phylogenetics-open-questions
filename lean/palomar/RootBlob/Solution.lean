module

public import RootBlob.GenealogyModel
public import RootBlob.ParentalRouting
public import RootBlob.ClockMixture

/-! Exact Challenge statements, proved from the concrete genealogy library. -/

@[expose] public section

noncomputable section

namespace RootBlobChallenge

open RootBlob
open scoped BigOperators

/-- Every two-leaf slice of the concrete finite-tree quartet kernel is positive. -/
theorem quartet_slice_positive (T : BinaryTree) (a b : T.Leaves) (w : T.Leaves → ℝ) :
    0 ≤ ∑ c, ∑ d, w c * w d * T.quartet a b c d := by
  exact T.quartet_psd a b w

/-- The exact energy identity behind the paired-sampling inequality. -/
theorem quartet_energy (T : BinaryTree) (μ ν : T.Leaves → ℝ)
    (hμ : ∑ a, μ a = 1) (hν : ∑ a, ν a = 1) :
    quartetForm T.quartet μ μ ν ν - 1 / 3 =
      quartetForm T.quartet μ μ (ν - μ) (ν - μ) := by
  exact quartet_energy_identity T.quartet T.quartet_laws μ ν hμ hν

/-- Two independent draws from each of two leaf distributions match at least one third. -/
theorem paired_sampling (T : BinaryTree) (μ ν : T.Leaves → ℝ)
    (hμ : IsProbability μ) (hν : IsProbability ν) :
    1 / 3 ≤ quartetForm T.quartet μ μ ν ν := by
  exact paired_sampling_bound T.quartet T.quartet_laws T.quartet_psd μ ν hμ hν

/-- Sampling-consistent concrete two-population genealogies have matching probability at least one third. -/
theorem two_population_matching_bound (G : GenealogyFamily) (q : ℝ)
    (hconsistent : PairConsistent (familyKernel G) q) : 1 / 3 ≤ q := by
  exact RootBlob.two_population_matching_bound G q hconsistent

/-- Quantitative strengthening when pair coalescence below the shared structure is possible. -/
theorem genealogy_stem_bound (G : GenealogyFamily) (q s : ℝ)
    (hconsistent : PairConsistent (familyKernel G) q) (hs : 0 ≤ s) :
    1 - 2 * s / 3 ≤ (1 - s) + s * q := by
  exact RootBlob.genealogy_stem_bound G q s hconsistent hs

/-- A positive chance of pre-boundary pair coalescence makes the one-third bound strict. -/
theorem genealogy_stem_strict (G : GenealogyFamily) (q s : ℝ)
    (hconsistent : PairConsistent (familyKernel G) q)
    (hs : 0 ≤ s) (hs1 : s < 1) : 1 / 3 < (1 - s) + s * q := by
  exact RootBlob.genealogy_stem_strict G q s hconsistent hs hs1

/-- Equal cross resolutions are no more probable than the matching resolution. -/
theorem matching_dominates_equal_alternatives (p r : ℝ)
    (hp : 1 / 3 ≤ p) (htotal : p + r + r = 1) : r ≤ p := by
  exact RootBlob.matching_dominates_equal_alternatives p r hp htotal

open RootBlob.Coalescent

/-- Paper theorem: concrete pair-clock restriction, including idempotence,
clock cardinality, retained-clock identification and the real generator identity. -/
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
  exact ⟨forestPrune_idempotent keep forest, pairPicks_length forest,
    retained_pair_clocks keep forest, kingman_generator_pruning_real keep test hperm forest⟩

/-- Paper theorem: conditional routing for every real probability vector on a finite parent set. -/
theorem conditional_parental_routing {P α : Type} [Fintype P] (p : ProbabilityVector P)
    (keep : α → Bool) (forest : List (RootBlob.Coalescent.Tree α)) (test : List (P × RootBlob.Coalescent.Tree α) → ℝ) :
    routingMean p forest (fun routed => test (pruneRouting keep routed)) =
      routingMean p (forestPrune keep forest) test := by
  exact routingMean_pruning p keep forest test

/-- The routing identity also holds after a finite mixture over a shared latent vector. -/
theorem finite_latent_parental_routing {H P α : Type} [Fintype H] [Fintype P]
    (latent : ProbabilityVector H) (parent : H → ProbabilityVector P)
    (keep : α → Bool) (forest : List (RootBlob.Coalescent.Tree α)) (test : List (P × RootBlob.Coalescent.Tree α) → ℝ) :
    mixtureRoutingMean latent parent forest (fun routed => test (pruneRouting keep routed)) =
      mixtureRoutingMean latent parent (forestPrune keep forest) test := by
  exact mixtureRoutingMean_pruning latent parent keep forest test

/-- Paper theorem: exact finite history counts and event restriction at one fixed capacity. -/
theorem finite_clock_histories {α : Type} (N k : Nat) (keep : α → Bool)
    (event : List (RootBlob.Coalescent.Tree α) → Bool)
    (hperm : ∀ xs ys, xs.Perm ys → event xs = event ys)
    (forest : List (RootBlob.Coalescent.Tree α)) (hforest : forest.length ≤ N) :
    (clockOutcomes N k forest).length = (N * (N - 1)) ^ k ∧
    (∀ next ∈ clockOutcomes N k forest, next.length ≤ N) ∧
    (clockOutcomes N k forest).countP (fun xs => event (forestPrune keep xs)) =
      (clockOutcomes N k (forestPrune keep forest)).countP event := by
  exact ⟨clockOutcomes_length N k forest hforest,
    fun next hnext => clockOutcomes_preserves_bound N k forest next hforest hnext,
    clockOutcomes_countP_pruning N k keep event hperm forest hforest⟩

/-- Positive capacity normalizes the finite counts to event probabilities. -/
theorem finite_clock_probability_pruning {α : Type} (N k : Nat) (hN : 2 ≤ N)
    (keep : α → Bool) (event : List (RootBlob.Coalescent.Tree α) → Bool)
    (hperm : ∀ xs ys, xs.Perm ys → event xs = event ys)
    (forest : List (RootBlob.Coalescent.Tree α)) (hforest : forest.length ≤ N) :
    0 ≤ clockProbability N k event forest ∧ clockProbability N k event forest ≤ 1 ∧
    clockProbability N k (fun xs => event (forestPrune keep xs)) forest =
      clockProbability N k event (forestPrune keep forest) := by
  exact ⟨clockProbability_nonneg N k event forest,
    clockProbability_le_one N k hN event forest hforest,
    clockProbability_pruning N k keep event hperm forest hforest⟩

/-- The explicit Poisson weights at mean N(N-1)t/2 are nonnegative and normalized. -/
theorem poisson_clock_weights (N : Nat) (t : ℝ) (ht : 0 ≤ t) :
    (∀ k, 0 ≤ poissonClockWeight N t k) ∧ HasSum (poissonClockWeight N t) 1 := by
  exact ⟨fun k => poissonClockWeight_nonneg N k t ht, poissonClockWeight_hasSum N t ht⟩

/-- The normalized clock-history mixture converges and gives event values in [0,1]. -/
theorem poisson_clock_probability {α : Type} (N : Nat) (hN : 2 ≤ N)
    (t : ℝ) (ht : 0 ≤ t) (event : List (RootBlob.Coalescent.Tree α) → Bool)
    (forest : List (RootBlob.Coalescent.Tree α)) (hforest : forest.length ≤ N) :
    Summable (fun k => poissonClockWeight N t k * clockProbability N k event forest) ∧
    0 ≤ poissonClockProbability N t event forest ∧
    poissonClockProbability N t event forest ≤ 1 := by
  exact ⟨poissonClockProbability_summable N hN t ht event forest hforest,
    poissonClockProbability_nonneg N t ht event forest,
    poissonClockProbability_le_one N hN t ht event forest hforest⟩

/-- Paper theorem: the explicit continuous-time mixture commutes with pruning,
with the identical admissible capacity N and time t on both sides. -/
theorem poisson_clock_pruning {α : Type} (N : Nat) (_hN : 2 ≤ N)
    (t : ℝ) (_ht : 0 ≤ t) (keep : α → Bool) (event : List (RootBlob.Coalescent.Tree α) → Bool)
    (hperm : ∀ xs ys, xs.Perm ys → event xs = event ys)
    (forest : List (RootBlob.Coalescent.Tree α)) (hforest : forest.length ≤ N) :
    poissonClockProbability N t (fun xs => event (forestPrune keep xs)) forest =
      poissonClockProbability N t event (forestPrune keep forest) := by
  exact poissonClockProbability_pruning N t keep event hperm forest hforest

end RootBlobChallenge
