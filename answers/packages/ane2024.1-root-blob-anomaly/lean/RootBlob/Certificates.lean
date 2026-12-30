module

public import RootBlob.GenealogyModel
public import RootBlob.ClockCapacity
public import RootBlob.ParentalRouting

@[expose] public section

noncomputable section

namespace RootBlob

open Coalescent

/-- `thm:psd` Every signed quartet slice of a binary genealogy is nonnegative. -/
theorem quartet_slice_positive (T : BinaryTree) (a b : T.Leaves) (w : T.Leaves → ℝ) :
    0 ≤ ∑ c, ∑ d, w c * w d * T.quartet a b c d := by
  exact T.quartet_psd a b w

/-- `thm:paired` The energy formula applies to repeated finite leaf samples. -/
theorem quartet_energy (T : BinaryTree) (μ ν : T.Leaves → ℝ)
    (hμ : ∑ a, μ a = 1) (hν : ∑ a, ν a = 1) :
    quartetForm T.quartet μ μ ν ν - 1 / 3 =
      quartetForm T.quartet μ μ (ν - μ) (ν - μ) := by
  exact quartet_energy_identity T.quartet T.quartet_laws μ ν hμ hν

/-- `thm:paired` Independent sampling from paired leaf distributions gives the bound. -/
theorem paired_sampling (T : BinaryTree) (μ ν : T.Leaves → ℝ)
    (hμ : IsProbability μ) (hν : IsProbability ν) :
    1 / 3 ≤ quartetForm T.quartet μ μ ν ν := by
  exact paired_sampling_bound T.quartet T.quartet_laws T.quartet_psd μ ν hμ hν

/-- `thm:generator` Pruning commutes with the real generator on order-invariant tests. -/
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

/-- `thm:routing` Conditional parental routing commutes with pruning. -/
theorem conditional_parental_routing {P α : Type} [Fintype P] (p : ProbabilityVector P)
    (keep : α → Bool) (forest : List (RootBlob.Coalescent.Tree α)) (test : List (P × RootBlob.Coalescent.Tree α) → ℝ) :
    routingMean p forest (fun routed => test (pruneRouting keep routed)) =
      routingMean p (forestPrune keep forest) test := by
  exact routingMean_pruning p keep forest test

/-- `thm:routing` A finite latent mixture preserves the routing identity. -/
theorem finite_latent_parental_routing {H P α : Type} [Fintype H] [Fintype P]
    (latent : ProbabilityVector H) (parent : H → ProbabilityVector P)
    (keep : α → Bool) (forest : List (RootBlob.Coalescent.Tree α)) (test : List (P × RootBlob.Coalescent.Tree α) → ℝ) :
    mixtureRoutingMean latent parent forest (fun routed => test (pruneRouting keep routed)) =
      mixtureRoutingMean latent parent (forestPrune keep forest) test := by
  exact mixtureRoutingMean_pruning latent parent keep forest test

/-- `thm:clocks` The padded histories have the predicted size and exact retained counts. -/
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

/-- `thm:clocks` Normalization preserves the finite restriction identity. -/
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

/-- `thm:poisson` The Poisson weights are nonnegative and normalized. -/
theorem poisson_clock_weights (N : Nat) (t : ℝ) (ht : 0 ≤ t) :
    (∀ k, 0 ≤ poissonClockWeight N t k) ∧ HasSum (poissonClockWeight N t) 1 := by
  exact ⟨fun k => poissonClockWeight_nonneg N k t ht, poissonClockWeight_hasSum N t ht⟩

/-- `thm:poisson` The mixed event series converges and gives a probability. -/
theorem poisson_clock_probability {α : Type} (N : Nat) (hN : 2 ≤ N)
    (t : ℝ) (ht : 0 ≤ t) (event : List (RootBlob.Coalescent.Tree α) → Bool)
    (forest : List (RootBlob.Coalescent.Tree α)) (hforest : forest.length ≤ N) :
    Summable (fun k => poissonClockWeight N t k * clockProbability N k event forest) ∧
    0 ≤ poissonClockProbability N t event forest ∧
    poissonClockProbability N t event forest ≤ 1 := by
  exact ⟨poissonClockProbability_summable N hN t ht event forest hforest,
    poissonClockProbability_nonneg N t ht event forest,
    poissonClockProbability_le_one N hN t ht event forest hforest⟩

/-- `thm:poisson` Pruning commutes with Poisson mixing at common capacity. -/
theorem poisson_clock_pruning {α : Type} (N : Nat) (_hN : 2 ≤ N)
    (t : ℝ) (_ht : 0 ≤ t) (keep : α → Bool) (event : List (RootBlob.Coalescent.Tree α) → Bool)
    (hperm : ∀ xs ys, xs.Perm ys → event xs = event ys)
    (forest : List (RootBlob.Coalescent.Tree α)) (hforest : forest.length ≤ N) :
    poissonClockProbability N t (fun xs => event (forestPrune keep xs)) forest =
      poissonClockProbability N t event (forestPrune keep forest) := by
  exact poissonClockProbability_pruning N t keep event hperm forest hforest

end RootBlob
