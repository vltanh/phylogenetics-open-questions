import CharacterJoins.Defs

open scoped BigOperators

namespace CharacterJoinsChallenge

theorem one_edge_attached_minimum {s : ℕ} (admissible : Allowed s) (inside : Fin s → ℕ)
    (best : ℕ) (hBest : IsLeast { value | ∃ a ∈ admissible, inside a = value } best)
    (parent : Fin s) :
    IsLeast { value | ∃ a ∈ admissible, inside a + unitCost parent a = value }
      (best + attachCost (minimizingStates admissible inside best) parent) := by
  sorry

theorem fitch_merge_at_a_root {s : ℕ} (left right : Allowed s)
    (hL : left.Nonempty) (hR : right.Nonempty) :
    IsLeast { value | ∃ a, attachCost left a + attachCost right a = value }
      (mergedCharge left right) ∧
    ∀ a, a ∈ mergedStates left right ↔
      attachCost left a + attachCost right a = mergedCharge left right := by
  sorry

theorem sharp_boundary_margin {m s : ℕ} (weights : Weights m) (left right : Signature m s)
    (hLeft : ∀ i, (left i).Nonempty) (hRight : ∀ i, (right i).Nonempty)
    (costLeft costRight : ℤ) :
    IsGreatest { value | ∃ ancestral,
      boundaryCost weights left costLeft ancestral -
        boundaryCost weights right costRight ancestral = value }
      (costLeft - costRight + boundaryMargin weights left right) := by
  sorry

theorem two_observed_leaves_force_the_boundary_score {s : ℕ} (possible : Allowed s)
    (observed : Fin s) :
    IsLeast { value | ∃ a, twoExtraLeaves possible observed a = value }
      (attachCost possible observed) := by
  sorry

theorem reference_distance_from_shared_count {n : ℕ} (reference candidate : Finset (Finset (Fin n)))
    (hRef : reference.card = n - 3) (hCand : candidate.card = n - 3) :
    splitDistance reference candidate = 2 * (n - 3 - shares reference candidate) := by
  sorry

theorem likelihood_join_homogeneity {m s : ℕ} (leftEdge rightEdge : Kernel s)
    (left right : Profiles m s) (leftScale rightScale : Fin m → ℝ) :
    joinProfile leftEdge rightEdge (multiplyScale leftScale left) (multiplyScale rightScale right) =
      multiplyScale (fun i => leftScale i * rightScale i)
        (joinProfile leftEdge rightEdge left right) := by
  sorry

theorem normalization_aggregates_site_scales {m s : ℕ} (weights : Weights m)
    (leftEdge rightEdge : Kernel s) (left right : Profiles m s)
    (leftScale rightScale localScale : Fin m → ℝ) (hLocal : ∀ i, 0 < localScale i) :
    let raw := joinProfile leftEdge rightEdge left right
    let shape := normalize localScale raw
    joinProfile leftEdge rightEdge (multiplyScale leftScale left) (multiplyScale rightScale right) =
      multiplyScale (fun i => leftScale i * rightScale i * localScale i) shape ∧
    productScale weights (fun i => leftScale i * rightScale i * localScale i) =
      productScale weights leftScale * productScale weights rightScale * productScale weights localScale := by
  sorry

theorem same_profile_likelihood_is_monotone {m s : ℕ} (weights : Weights m)
    (rootPrior : Vector s) (edge : Kernel s)
    (outgroup : Signature m s) (profile : Profiles m s) (q q' : ℝ)
    (hPrior : ∀ a, 0 ≤ rootPrior a) (hEdge : ∀ a b, 0 ≤ edge a b)
    (hProfile : ∀ i a, 0 ≤ profile i a) (hOrder : q ≤ q') :
    attachLikelihood weights rootPrior edge outgroup profile q ≤
      attachLikelihood weights rootPrior edge outgroup profile q' := by
  sorry

theorem capped_buckets_preserve_distinct_join_ranks {A B T : Type}
    [DecidableEq A] [DecidableEq B] [DecidableEq T]
    (allLeft keptLeft : Finset A) (allRight keptRight : Finset B)
    (leftScore : A → ℝ) (rightScore : B → ℝ) (topology : A × B → T)
    (jointScore : A × B → ℝ) (width : ℕ) (cutoff : ℝ)
    (hLeft : goodCap allLeft keptLeft leftScore width)
    (hRight : goodCap allRight keptRight rightScore width)
    (hLeftInjective : ∀ r, Function.Injective (fun l => topology (l, r)))
    (hRightInjective : ∀ l, Function.Injective (fun r => topology (l, r)))
    (hMonotone : ∀ l l' r r', leftScore l ≤ leftScore l' → rightScore r ≤ rightScore r' →
      jointScore (l, r) ≤ jointScore (l', r')) :
    min width (distinctQualified (allLeft.product allRight) topology jointScore cutoff).card =
      min width (distinctQualified (keptLeft.product keptRight) topology jointScore cutoff).card := by
  sorry

theorem product_probability_perturbation {m : ℕ} (left right : Fin m → ℝ) (delta : ℝ)
    (hDelta : 0 ≤ delta) (hL : ∀ i, 0 ≤ left i ∧ left i ≤ 1)
    (hR : ∀ i, 0 ≤ right i ∧ right i ≤ 1) (hDistance : ∀ i, |left i - right i| ≤ delta) :
    |(∏ i, left i) - ∏ i, right i| ≤ (m : ℝ) * delta := by
  sorry

end CharacterJoinsChallenge
