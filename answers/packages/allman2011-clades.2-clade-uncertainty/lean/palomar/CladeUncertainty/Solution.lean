import CladeUncertainty.Main

namespace CladeUncertaintyChallenge

open CladeUncertainty Finset

variable {α ι : Type*} [DecidableEq α] [DecidableEq ι]
variable {Ω : Type*} [Fintype Ω]

/-- Theorem 1: original invariant identity. -/
theorem invariant_eq_clade_score (H : Finset (Finset α)) (A C : Finset α)
    (a b : α) (ha : a ∈ A) (hb : b ∈ A) (hab : a ≠ b) (dis : Disjoint A C) :
    invariantScore H A C a b = cladeScore H A C a b := by
  exact CladeUncertainty.invariant_eq_clade_score H A C a b ha hb hab dis

/-- Theorem 1: selected clades form a chain. -/
theorem hit_chain (H : Finset (Finset α)) (lam : Laminar H)
    (A C : Finset α) (nonempty : C.Nonempty) (a b : α)
    (D E : Finset α) (hd : D ∈ hits H (outsideSelector A C) a b)
    (he : E ∈ hits H (outsideSelector A C) a b) : D ⊆ E ∨ E ⊆ D := by
  exact CladeUncertainty.hit_chain H lam A C nonempty a b D E hd he

/-- Theorem 1: opposite chains cannot coexist. -/
theorem opposite_hits_impossible (H : Finset (Finset α)) (lam : Laminar H)
    (A C : Finset α) (nonempty : C.Nonempty) (a b : α)
    (D E : Finset α) (hd : D ∈ hits H (outsideSelector A C) a b)
    (he : E ∈ hits H (outsideSelector A C) b a) : False := by
  exact CladeUncertainty.opposite_hits_impossible H lam A C nonempty a b D E hd he

/-- Theorem 1: chain length bound. -/
theorem hit_count_bound (H : Finset (Finset α)) (lam : Laminar H)
    (A C : Finset α) (nonempty : C.Nonempty) (a b : α) (ha : a ∈ A) (hb : b ∈ A) :
    (hits H (outsideSelector A C) a b).card ≤ A.card - 1 := by
  exact CladeUncertainty.hit_count_bound H lam A C nonempty a b ha hb

/-- Theorem 1: signed score bound. -/
theorem clade_score_bound (H : Finset (Finset α)) (lam : Laminar H)
    (A C : Finset α) (nonempty : C.Nonempty) (a b : α) (ha : a ∈ A) (hb : b ∈ A) :
    |cladeScore H A C a b| ≤ ((A.card - 1 : ℕ) : ℤ) := by
  exact CladeUncertainty.clade_score_bound H lam A C nonempty a b ha hb

/-- Theorem 2: prefix neutrality. -/
theorem clade_score_prefix (P H : Finset (Finset α)) (A C : Finset α)
    (nonempty : C.Nonempty) (a b : α) (ha : a ∈ A) (hb : b ∈ A)
    («prefix» : ∀ D ∈ P, D ⊆ A ∨ Disjoint D A) :
    cladeScore (P ∪ H) A C a b = cladeScore H A C a b := by
  exact CladeUncertainty.clade_score_prefix P H A C nonempty a b ha hb «prefix»

/-- Theorem 2: expanded score bridge. -/
theorem expanded_contrast (blocks : ι → Finset α) (disjoint : DisjointBlocks blocks)
    (nonempty : ∀ i, (blocks i).Nonempty) (H : Finset (Finset ι))
    (A C : Finset α) (i j : ι) (a b : α) (ha : a ∈ blocks i) (hb : b ∈ blocks j) :
    cladeScore (H.image (expand blocks)) A C a b =
      contrast H (expandedSelector blocks A C) i j := by
  exact CladeUncertainty.expanded_contrast blocks disjoint nonempty H A C i j a b ha hb

/-- Theorem 2: whole-block action. -/
theorem expanded_block_swap (blocks : ι → Finset α) (disjoint : DisjointBlocks blocks)
    (nonempty : ∀ i, (blocks i).Nonempty) (H : Finset (Finset ι))
    (A C : Finset α) (i j : ι) (a b : α) (ha : a ∈ blocks i) (hb : b ∈ blocks j)
    (hi : blocks i ⊆ A) (hj : blocks j ⊆ A) :
    cladeScore ((swapFamily i j H).image (expand blocks)) A C a b =
      -cladeScore (H.image (expand blocks)) A C a b := by
  exact CladeUncertainty.expanded_block_swap blocks disjoint nonempty H A C i j a b ha hb hi hj

/-- Theorem 2: one entering lineage. -/
theorem expanded_same_block_zero {ι α : Type*} [DecidableEq ι] [DecidableEq α]
    (blocks : ι → Finset α) (disjoint : DisjointBlocks blocks)
    (nonempty : ∀ i, (blocks i).Nonempty) (H : Finset (Finset ι))
    (A C : Finset α) (i : ι) (a b : α) (ha : a ∈ blocks i) (hb : b ∈ blocks i) :
    cladeScore (H.image (expand blocks)) A C a b = 0 := by
  exact CladeUncertainty.expanded_same_block_zero blocks disjoint nonempty H A C i a b ha hb

/-- Theorem 3: symmetric finite block law. -/
theorem expanded_law_symmetric {ι α Ω : Type*} [DecidableEq ι] [DecidableEq α]
    [Fintype Ω] (blocks : ι → Finset α) (disjoint : DisjointBlocks blocks)
    (nonempty : ∀ i, (blocks i).Nonempty) (H : Ω → Finset (Finset ι))
    (A C : Finset α) (i j : ι) (a b : α) (ha : a ∈ blocks i) (hb : b ∈ blocks j)
    (hi : blocks i ⊆ A) (hj : blocks j ⊆ A)
    (p : Ω → ℝ) (e : Ω ≃ Ω) (hp : ∀ ω, p (e ω) = p ω)
    (action : ∀ ω, H (e ω) = swapFamily i j (H ω)) (r : ℤ) :
    mass p (fun ω => cladeScore ((H ω).image (expand blocks)) A C a b) r =
      mass p (fun ω => cladeScore ((H ω).image (expand blocks)) A C a b) (-r) := by
  exact CladeUncertainty.expanded_law_symmetric blocks disjoint nonempty H A C i j a b ha hb hi hj p e hp action r

/-- Theorem 3: zero mean. -/
theorem first_moment_zero (p : Ω → ℝ) (z : Ω → ℤ) (e : Ω ≃ Ω)
    (hp : ∀ ω, p (e ω) = p ω) (hz : ∀ ω, z (e ω) = -z ω) :
    firstMoment p z = 0 := by
  exact CladeUncertainty.first_moment_zero p z e hp hz

/-- Theorem 3: finite mixtures. -/
theorem mixture_mass_symmetric {Γ Ω : Type*} [Fintype Γ] [Fintype Ω]
    (w : Γ → ℝ) (p : Γ → Ω → ℝ) (z : Γ → Ω → ℤ)
    (symmetric : ∀ g r, mass (p g) (z g) r = mass (p g) (z g) (-r)) (r : ℤ) :
    (∑ g, w g * mass (p g) (z g) r) = ∑ g, w g * mass (p g) (z g) (-r) := by
  exact CladeUncertainty.mixture_mass_symmetric w p z symmetric r

/-- Theorem 3: observation-kernel condition. -/
theorem observation_kernel_invariant {Ω Ψ : Type*} [Fintype Ω]
    (p : Ω → ℝ) (K : Ω → Ψ → ℝ) (e : Ω ≃ Ω) (f : Ψ ≃ Ψ)
    (hp : ∀ ω, p (e ω) = p ω)
    (hk : ∀ ω ψ, K (e ω) (f ψ) = K ω ψ) (ψ : Ψ) :
    (∑ ω, p ω * K ω (f ψ)) = ∑ ω, p ω * K ω ψ := by
  exact CladeUncertainty.observation_kernel_invariant p K e f hp hk ψ

/-- Theorem 4: conditional product signs. -/
theorem product_sign_mass {ι : Type*} [Fintype ι] (p : ι → ℤ → ℝ)
    (symmetric : ∀ i r, p i (-r) = p i r) (a : ι → ℤ) (s : ι → Bool) :
    signMass p a s = ∏ i, p i (a i) := by
  exact CladeUncertainty.product_sign_mass p symmetric a s

/-- Theorem 4: exact inclusive-tail bound. -/
theorem rank_calibration {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    (t : Ω → ℕ) (k : ℕ) : (rejected t k).card ≤ k := by
  exact CladeUncertainty.rank_calibration t k

/-- Theorem 4: signed-sum test. -/
theorem sign_rank_calibration (xs : List ℤ) (k : ℕ) :
    (rejected (fun i : Fin (signedSums xs).length =>
      ((signedSums xs).get i).natAbs) k).card ≤ k := by
  exact CladeUncertainty.sign_rank_calibration xs k

/-- Theorem 5: integer recurrence correctness. -/
theorem ways_correct (xs : List ℤ) (s : ℤ) :
    ways xs s = occurrences s (signedSums xs) := by
  exact CladeUncertainty.ways_correct xs s

/-- Theorem 5: sign-vector count. -/
theorem signed_sums_length (xs : List ℤ) : (signedSums xs).length = 2 ^ xs.length := by
  exact CladeUncertainty.signed_sums_length xs

/-- Theorem 5: conditional first moment. -/
theorem signed_sums_mean_zero (xs : List ℤ) : (signedSums xs).sum = 0 := by
  exact CladeUncertainty.signed_sums_mean_zero xs

/-- Theorem 5: conditional second moment. -/
theorem signed_sums_second_moment (xs : List ℤ) :
    squareSum (signedSums xs) = (2 : ℤ) ^ xs.length * squareSum xs := by
  exact CladeUncertainty.signed_sums_second_moment xs

/-- Theorem 5: uniform conditional variance. -/
theorem conditional_variance (xs : List ℤ) :
    (squareSum (signedSums xs) : ℚ) / (signedSums xs).length = (squareSum xs : ℚ) := by
  exact CladeUncertainty.conditional_variance xs

/-- Theorem 5: variance of the empirical invariant. -/
theorem conditional_mean_variance (xs : List ℤ) :
    ((squareSum (signedSums xs) : ℚ) / (signedSums xs).length) / (xs.length : ℚ) ^ 2 =
      (squareSum xs : ℚ) / (xs.length : ℚ) ^ 2 := by
  exact CladeUncertainty.conditional_mean_variance xs

/-- Theorem 5: support bound. -/
theorem signed_sum_bound (xs : List ℤ) (s : ℤ) (hs : s ∈ signedSums xs) :
    |s| ≤ absoluteBudget xs := by
  exact CladeUncertainty.signed_sum_bound xs s hs

/-- Theorem 5: finite DP support. -/
theorem ways_zero_outside_budget (xs : List ℤ) (s : ℤ) (h : absoluteBudget xs < |s|) :
    ways xs s = 0 := by
  exact CladeUncertainty.ways_zero_outside_budget xs s h

/-- Proposition 6: actual binary quartet trees. -/
theorem examples_are_trees :
    (∀ i s, IsCaterpillar4 (leftSample i s)) ∧
      (∀ i s, IsCaterpillar4 (rightSample i s)) := by
  exact CladeUncertainty.examples_are_trees

/-- Proposition 6: every clade marginal agrees. -/
theorem identical_clade_marginals :
    ∀ D : Finset (Fin 4), cladeCount leftSample D = cladeCount rightSample D := by
  exact CladeUncertainty.identical_clade_marginals

/-- Proposition 6: both means vanish. -/
theorem example_zero_means :
    (∑ i, ∑ s : Bool, exampleScore (leftSample i s)) = 0 ∧
      (∑ i, ∑ s : Bool, exampleScore (rightSample i s)) = 0 := by
  exact CladeUncertainty.example_zero_means

/-- Proposition 6: different second moments. -/
theorem example_different_second_moments :
    (∑ i, ∑ s : Bool, exampleScore (leftSample i s) ^ 2) = 8 ∧
      (∑ i, ∑ s : Bool, exampleScore (rightSample i s) ^ 2) = 4 := by
  exact CladeUncertainty.example_different_second_moments

/-- Proposition 6: exact variances. -/
theorem example_variances : (8 : ℚ) / 6 = 4 / 3 ∧ (4 : ℚ) / 6 = 2 / 3 := by
  exact CladeUncertainty.example_variances

end CladeUncertaintyChallenge
