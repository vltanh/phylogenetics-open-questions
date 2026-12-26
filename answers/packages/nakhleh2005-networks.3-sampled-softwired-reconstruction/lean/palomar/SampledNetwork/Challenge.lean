import SampledNetwork.Defs

set_option autoImplicit false

namespace SampledNetworkChallenge

open scoped BigOperators
open SampledNetwork

/-- Lemma 1, restriction to S depends only on blocks with three or more selected outlets. -/
theorem local_switching {V X : Type} [Fintype V] [DecidableEq V]
    [Fintype X] [DecidableEq X] (N : Network V X) (hN : N.binaryTreeChild)
    (S : Finset X) (hS : S.Nonempty) (s t : V → V)
    (hs : N.legalSwitch s) (ht : N.legalSwitch t)
    (same : ∀ B ∈ N.activeBlocks S, ∀ v ∈ B, N.retic v → s v = t v) :
    N.projectedClusters s S = N.projectedClusters t S := by
  sorry

/-- Lemma 1, the branch surplus bound and the number of possible restrictions. -/
theorem count_local_restrictions {V X : Type} [Fintype V] [DecidableEq V]
    [Fintype X] [DecidableEq X] (N : Network V X) (hN : N.binaryTreeChild)
    (S : Finset X) (hS : S.Nonempty) (k : ℕ) (hk : N.levelAtMost k) :
    (N.activeBlocks S).card ≤ (S.card - 1) / 2 ∧
    (N.restrictions S).card ≤ 2 ^ (k * ((S.card - 1) / 2)) := by
  sorry

/-- A supported proper cluster is certain or is witnessed by a single block state. -/
theorem local_cluster {V X : Type} [Fintype V] [DecidableEq V]
    [Fintype X] [DecidableEq X] (N : Network V X) (hN : N.binaryTreeChild)
    (C : Finset X) (hC : C ∈ N.softwired) :
    (∀ t, N.legalSwitch t → C ∈ N.projectedClusters t Finset.univ) ∨
    (∃ B ∈ N.blocks, 1 < B.card ∧ ∃ s, N.legalSwitch s ∧
      ∀ t, N.legalSwitch t → (∀ v ∈ B, N.retic v → s v = t v) →
        C ∈ N.projectedClusters t Finset.univ) := by
  sorry

/-- Lemma 3, a cluster intersection certifies a triple. -/
theorem triple_projection {V X : Type} [Fintype V] [DecidableEq V]
    [Fintype X] [DecidableEq X] (N : Network V X) (hN : N.binaryTreeChild)
    (a b c : X) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    (∃ s, N.legalSwitch s ∧ ({a,b} : Finset X) ∈ N.projectedClusters s {a,b,c}) ↔
      ∃ C ∈ N.softwired, C ∩ ({a,b,c} : Finset X) = {a,b} := by
  sorry

/-- The clean union bound for an indexed family of witnesses.
    Witnesses can be patterns, retained clusters, or latent blob states. -/
theorem witness_union_bound {Ω W P : Type} [Fintype Ω] [DecidableEq W]
    [Fintype P] [DecidableEq P] {m : ℕ}
    (w : Fin m → Ω → ℝ) (β : ℝ) (hβ : 0 < β ∧ β ≤ 1)
    (nonneg : ∀ i x, 0 ≤ w i x) (total : ∀ i, (∑ x, w i x) = 1)
    (target : Finset P) (witnesses : Finset W)
    (event : W → Fin m → Ω → Prop) (record : Fin m → Ω → Finset P)
    (no_false : ∀ i x, record i x ⊆ target)
    (minmass : ∀ z ∈ witnesses, ∀ i, β ≤ eventMass (w i) (event z i))
    (covered : ∀ p ∈ target, ∃ z ∈ witnesses, ∀ i x, event z i x → p ∈ record i x) :
    productMass w (fun sample => recovered 0 (fun i => record i (sample i)) ≠ target)
      ≤ (witnesses.card : ℝ) * Real.exp (-(m : ℝ) * β) := by
  sorry

/-- The replacement bound for the same witnesses. Changed records may depend on the whole sample. -/
theorem witness_replacement_bound {Ω W P : Type} [Fintype Ω] [DecidableEq W]
    [Fintype P] [DecidableEq P] {m : ℕ}
    (w : Fin m → Ω → ℝ) (β : ℝ) (hβ : 0 < β ∧ β ≤ 1)
    (nonneg : ∀ i x, 0 ≤ w i x) (total : ∀ i, (∑ x, w i x) = 1)
    (target : Finset P) (witnesses : Finset W)
    (event : W → Fin m → Ω → Prop) (record : Fin m → Ω → Finset P)
    (no_false : ∀ i x, record i x ⊆ target)
    (minmass : ∀ z ∈ witnesses, ∀ i, β ≤ eventMass (w i) (event z i))
    (covered : ∀ p ∈ target, ∃ z ∈ witnesses, ∀ i x, event z i x → p ∈ record i x)
    (changed : (Fin m → Ω) → Fin m → Finset P) (b : ℕ)
    (at_most : ∀ sample, changeCount (fun i => record i (sample i)) (changed sample) ≤ b)
    (margin : 2 * (b : ℝ) < (m : ℝ) * β) :
    productMass w (fun sample => recovered b (changed sample) ≠ target)
      ≤ (witnesses.card : ℝ) *
        Real.exp (-((m : ℝ) * β - 2 * (b : ℝ)) ^ 2 / (2 * (m : ℝ) * β)) := by
  sorry

/-- Theorem 5 after identifying full sampled trees with their pendant triples. -/
theorem unrevealed_bits_lower (m g : ℕ) (η : ℝ) (hη : 0 < η ∧ η ≤ 1 / 2)
    (estimate : (Fin m → Fin g → Option Bool) → (Fin g → Bool)) :
    ∃ bits : Fin g → Bool,
      eventMass (flagMass η) (fun flags => estimate (reveal bits flags) = bits)
        ≤ (1 - (1 - η) ^ m / 2) ^ g := by
  sorry

end SampledNetworkChallenge
