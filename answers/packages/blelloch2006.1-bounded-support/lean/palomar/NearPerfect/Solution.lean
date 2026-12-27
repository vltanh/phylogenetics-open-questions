module

public import NearPerfect.Main

@[expose] public section

namespace NearPerfectChallenge

open NearPerfect

/-- Lemma 1. State refinement characterizes the allowed parsimony excess. -/
theorem refinement_iff_budget {n m : ℕ} (hn : 0 < n) (P : CharacterMatrix n m)
    (E : Eligibility m) (q : ℕ) :
    Feasible P E q ↔ ∃ Q, Within P E q P Q ∧ Compatible Q := by
  exact NearPerfect.refinement_iff_budget hn P E q

/-- Label normalization in Section 2, preserving convexity outside the eligible states. -/
theorem normalize_labels {n m : ℕ} {P : CharacterMatrix n m} (E : Eligibility m)
    (T : Realization P) (hT : ConvexOutside E T) :
    ∃ U : Realization P, ConvexOutside E U ∧ U.cost ≤ T.cost ∧
      Function.Injective (fun v i => U.label i v) := by
  exact NearPerfect.normalize_labels E T hT

/-- Lemma 2. Convex assignments correspond to displayed pullback splits of a state tree. -/
theorem state_tree_replacement {n l : ℕ} (hl : 2 ≤ l) (p : Fin n → Fin l)
    (hp : Function.Surjective p) (T : Tree) (taxon : Fin n → Fin T.order) :
    (∃ f : Fin T.order → Fin l, (∀ x, f (taxon x) = p x) ∧
      ∀ s, T.FiberConnected f s) ↔
    ∃ K : Tree, ∃ encode : Fin l → Fin K.order, Function.Bijective encode ∧
      ∀ side, PullbackSplit K encode p side → Displays T taxon side := by
  exact NearPerfect.state_tree_replacement hl p hp T taxon

/-- Lemma 3. A bounded union of ternary obstructions hits every compatible refinement. -/
theorem bounded_witness {n m : ℕ} (hn : 0 < n) (Q : CharacterMatrix n m) (R d : ℕ)
    (hR : 4 ≤ R) (hr : ∀ i, (blocks Q i).card ≤ R) (hd : highColumns Q ≤ d)
    (hQ : ¬Compatible Q) :
    ∃ W : Finset (Fin m), W.card ≤ 3 * variantBound R d ∧ Witness Q W := by
  exact NearPerfect.bounded_witness hn Q R d hR hr hd hQ

/-- Theorem 4, the local branching bound before substituting the witness size. -/
theorem bounded_moves {n m : ℕ} (P Q : CharacterMatrix n m) (E : Eligibility m)
    (b R : ℕ) (support : EligibleSupport P E b) (refines : Finer Q P)
    (hr : ∀ i, (blocks Q i).card ≤ R) (W : Finset (Fin m)) :
    ∃ next : List (CharacterMatrix n m), next.length ≤ W.card * R * 2 ^ b ∧
      ∀ Q', Q' ∈ next ↔ ∃ i ∈ W, OneSplit P E i Q Q' := by
  exact NearPerfect.bounded_moves P Q E b R support refines hr W

/-- Theorem 4, correctness of the bounded witness search with a valid witness selector. -/
theorem witness_search_iff_budget {n m : ℕ} (hn : 0 < n) (P : CharacterMatrix n m)
    (E : Eligibility m) (q b : ℕ) (support : EligibleSupport P E b)
    (choose : CharacterMatrix n m → Finset (Fin m))
    (valid : ∀ Q, Finer Q P → ¬Compatible Q → Witness Q (choose Q)) :
    Search P E choose q P ↔ Feasible P E q := by
  exact NearPerfect.witness_search_iff_budget hn P E q b support choose valid

end NearPerfectChallenge
