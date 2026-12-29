module

public import SampledNetwork

set_option autoImplicit false

@[expose] public section

namespace SampledNetworkChallenge
open SampledNetwork Finset Relation
open scoped BigOperators

theorem decode_pairs {V X : Type} [Fintype V] [Fintype X] [DecidableEq X]
    (N : Network V X) (hN : N.binary) (τ : V → ℕ) (ht : N.temporal τ)
    (Q : Finset (Duo X)) (lo : N.required ⊆ Q) (up : Q ⊆ N.possible) :
    decode Q = N.hierarchy := by
  exact Proof.decode_pairs N hN τ ht Q lo up

theorem compressed_identification {V W X : Type} [Fintype V] [Fintype W]
    [Fintype X] [DecidableEq X] (N : Network V X) (M : Network W X)
    (hn : N.binary) (hm : M.binary) (τ : V → ℕ) (σ : W → ℕ)
    (tn : N.temporal τ) (tm : M.temporal σ) (eq : N.hierarchy = M.hierarchy) :
    N.skeletonIso M := by
  exact Proof.compressed_identification N M hn hm τ σ tn tm eq

theorem displays_iff {V W X : Type} [Fintype V] [DecidableEq V]
    [Fintype W] [DecidableEq W] [Fintype X] [DecidableEq X]
    (N : Network V X) (M : Network W X) (hn : N.binary) (hm : M.binary)
    (τ : V → ℕ) (σ : W → ℕ) (tn : N.temporal τ) (tm : M.temporal σ) :
    N.restrictions univ = M.restrictions univ ↔ N.skeletonIso M := by
  exact Proof.displays_iff N M hn hm τ σ tn tm

theorem stack_ambiguity :
    ∃ N M : Network (Fin 15) (Fin 5), N.binary ∧ M.binary ∧
      (∃ τ, N.temporal τ) ∧ (∃ σ, M.temporal σ) ∧
      N.restrictions univ = M.restrictions univ ∧ N.softwired = M.softwired ∧
      ¬N.isomorphic M := by
  exact Proof.stack_ambiguity

theorem pooled_ambiguity :
    ∃ N M : Network (Fin 11) (Fin 4), N.binaryTreeChild ∧ M.binaryTreeChild ∧
      (∃ τ, N.temporal τ) ∧ (∃ σ, M.temporal σ) ∧ N.softwired = M.softwired ∧
      N.restrictions univ ≠ M.restrictions univ ∧ ¬N.isomorphic M := by
  exact Proof.pooled_ambiguity

theorem temporal_reconstruction {V W X : Type} [Fintype V] [DecidableEq V]
    [Fintype W] [DecidableEq W] [Fintype X] [DecidableEq X]
    (N : Network V X) (M : Network W X)
    (hN : N.binaryTreeChild) (hM : M.binaryTreeChild)
    (τ : V → ℕ) (σ : W → ℕ) (tN : N.temporal τ) (tM : M.temporal σ)
    (e : N.support = M.support) : N.isomorphic M := by
  exact Proof.temporal_reconstruction N M hN hM τ σ tN tM e

theorem compatible_models {V W X : Type} [Fintype V] [DecidableEq V]
    [Fintype W] [DecidableEq W] [Fintype X] [DecidableEq X]
    (N : Network V X) (M : Network W X) (hn : N.binaryTreeChild) (hm : M.binaryTreeChild)
    (τ : V → ℕ) (σ : W → ℕ) (tn : N.temporal τ) (tm : M.temporal σ)
    (Q : Finset (Duo X)) (a : N.required ⊆ Q) (b : Q ⊆ N.possible)
    (c : M.required ⊆ Q) (d : Q ⊆ M.possible) : N.isomorphic M := by
  exact Proof.compatible_models N M hn hm τ σ tn tm Q a b c d

theorem local_switching {V X : Type} [Fintype V] [DecidableEq V]
    [Fintype X] [DecidableEq X] (N : Network V X) (hN : N.binaryTreeChild)
    (S : Finset X) (hS : S.Nonempty) (s t : V → V)
    (hs : N.legalSwitch s) (ht : N.legalSwitch t)
    (same : ∀ B ∈ N.activeBlocks S, ∀ v ∈ B, N.retic v → s v = t v) :
    N.projectedClusters s S = N.projectedClusters t S := by
  exact Proof.local_switching N hN S hS s t hs ht same

theorem count_local_restrictions {V X : Type} [Fintype V] [DecidableEq V]
    [Fintype X] [DecidableEq X] (N : Network V X) (hN : N.binaryTreeChild)
    (S : Finset X) (hS : S.Nonempty) (k : ℕ) (hk : N.levelAtMost k) :
    (N.activeBlocks S).card ≤ (S.card - 1) / 2 ∧
    (N.restrictions S).card ≤ 2 ^ (k * ((S.card - 1) / 2)) := by
  exact Proof.count_local_restrictions N hN S hS k hk

theorem local_cluster {V X : Type} [Fintype V] [DecidableEq V]
    [Fintype X] [DecidableEq X] (N : Network V X) (hN : N.binaryTreeChild)
    (C : Finset X) (hC : C ∈ N.softwired) :
    (∀ t, N.legalSwitch t → C ∈ N.projectedClusters t Finset.univ) ∨
    (∃ B ∈ N.blocks, 1 < B.card ∧ ∃ s, N.legalSwitch s ∧
      ∀ t, N.legalSwitch t → (∀ v ∈ B, N.retic v → s v = t v) →
        C ∈ N.projectedClusters t Finset.univ) := by
  exact Proof.local_cluster N hN C hC

theorem triple_projection {V X : Type} [Fintype V] [DecidableEq V]
    [Fintype X] [DecidableEq X] (N : Network V X) (hN : N.binaryTreeChild)
    (a b c : X) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    (∃ s, N.legalSwitch s ∧ ({a,b} : Finset X) ∈ N.projectedClusters s {a,b,c}) ↔
      ∃ C ∈ N.softwired, C ∩ ({a,b,c} : Finset X) = {a,b} := by
  exact Proof.triple_projection N hN a b c hab hac hbc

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
  exact Proof.witness_union_bound w β hβ nonneg total target witnesses event record no_false minmass covered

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
  exact Proof.witness_replacement_bound w β hβ nonneg total target witnesses event record no_false minmass covered changed b at_most margin

theorem sampled_pairs {V X Ω : Type} [Fintype V] [DecidableEq V] [Fintype X]
    [DecidableEq X] [Fintype Ω] {m : ℕ} (N : Network V X)
    (hN : N.binary) (τ : V → ℕ) (ht : N.temporal τ) (k : ℕ) (level : N.levelAtMost k)
    (w : Fin m → Ω → ℝ) (sw : Fin m → Ω → V → V)
    (nonneg : ∀ i x, 0 ≤ w i x) (total : ∀ i, (∑ x, w i x) = 1)
    (legal : ∀ i x, N.legalSwitch (sw i x)) (α β : ℝ)
    (hα : 0 < α) (hβ : 0 < β ∧ β ≤ 1) (law : N.marginal w sw β)
    (R : Fin m → Ω → Finset (Duo X))
    (showing : retain w (fun i x => N.pairs (sw i x)) R α) :
    productMass w (fun a => decode (recovered 0 (fun i => R i (a i))) ≠ N.hierarchy) ≤
      (((2+3*k) * (Fintype.card X-1) : ℕ) : ℝ) * Real.exp (-(m : ℝ) * (α*β)) ∧
    ∀ (b : ℕ) (D : (Fin m → Ω) → Fin m → Finset (Duo X)),
      (∀ a, changeCount (fun i => R i (a i)) (D a) ≤ b) → 2 * (b : ℝ) < m * (α*β) →
      productMass w (fun a => decode (recovered b (D a)) ≠ N.hierarchy) ≤
        (((2+3*k) * (Fintype.card X-1) : ℕ) : ℝ) * risk m (α*β) b := by
  exact Proof.sampled_pairs N hN τ ht k level w sw nonneg total legal α β hα hβ law R showing

theorem pair_tail {V X Ω : Type} [Fintype V] [DecidableEq V] [Fintype X]
    [DecidableEq X] [Fintype Ω] {m : ℕ} (N : Network V X)
    (hN : N.binary) (τ : V → ℕ) (ht : N.temporal τ) (k : ℕ) (level : N.levelAtMost k)
    (w : Fin m → Ω → ℝ) (sw : Fin m → Ω → V → V)
    (nonneg : ∀ i x, 0 ≤ w i x) (total : ∀ i, (∑ x, w i x) = 1)
    (legal : ∀ i x, N.legalSwitch (sw i x)) (α β : ℝ)
    (hα : 0 < α) (hβ : 0 < β ∧ β ≤ 1) (law : N.marginal w sw β)
    (R : Fin m → Ω → Finset (Duo X))
    (hα1 : α ≤ 1) (showing : retain w (fun i x => N.pairs (sw i x)) R α)
    (b : ℕ) (D : (Fin m → Ω) → Fin m → Finset (Duo X))
    (change : ∀ a, changeCount (fun i => R i (a i)) (D a) ≤ b) :
    productMass w (fun a => decode (recovered b (D a)) ≠ N.hierarchy) ≤
      (((2+3*k) * (Fintype.card X-1) : ℕ) : ℝ) * sparseTail m (α*β) b := by
  exact Proof.pair_tail N hN τ ht k level w sw nonneg total legal α β hα hβ law R hα1 showing b D change

theorem sampled_trees {V X Ω : Type} [Fintype V] [DecidableEq V] [Fintype X]
    [DecidableEq X] [Fintype Ω] {m : ℕ} (N : Network V X)
    (hN : N.binaryTreeChild) (k : ℕ) (level : N.levelAtMost k)
    (w : Fin m → Ω → ℝ) (sw : Fin m → Ω → V → V)
    (nonneg : ∀ i x, 0 ≤ w i x) (total : ∀ i, (∑ x, w i x) = 1)
    (legal : ∀ i x, N.legalSwitch (sw i x)) (β : ℝ)
    (hβ : 0 < β ∧ β ≤ 1) (law : N.marginal w sw β) :
    productMass w (fun a => recovered 0 (fun i => N.patterns (sw i (a i))) ≠ N.support) ≤
      ((min N.support.card (1 + (Fintype.card X - 1) / 2 * 2^k) : ℕ) : ℝ) *
        Real.exp (-(m : ℝ) * β) ∧
    ∀ (b : ℕ) (D : (Fin m → Ω) → Fin m → Finset (Finset X × Finset (Finset X))),
      (∀ a, changeCount (fun i => N.patterns (sw i (a i))) (D a) ≤ b) →
      2 * (b : ℝ) < m * β →
      productMass w (fun a => recovered b (D a) ≠ N.support) ≤
        ((min N.support.card (1 + (Fintype.card X - 1) / 2 * 2^k) : ℕ) : ℝ) * risk m β b := by
  exact Proof.sampled_trees N hN k level w sw nonneg total legal β hβ law

theorem sampled_clusters {V X Ω : Type} [Fintype V] [DecidableEq V] [Fintype X]
    [DecidableEq X] [Fintype Ω] {m : ℕ} (N : Network V X)
    (hN : N.binaryTreeChild) (k : ℕ) (level : N.levelAtMost k)
    (w : Fin m → Ω → ℝ) (sw : Fin m → Ω → V → V)
    (nonneg : ∀ i x, 0 ≤ w i x) (total : ∀ i, (∑ x, w i x) = 1)
    (legal : ∀ i x, N.legalSwitch (sw i x)) (α β : ℝ)
    (hα : 0 < α) (hβ : 0 < β ∧ β ≤ 1) (law : N.marginal w sw β)
    (R : Fin m → Ω → Finset (Finset X))
    (showing : retain w (fun i x => N.projectedClusters (sw i x) univ) R α) :
    productMass w (fun a => recovered 0 (fun i => R i (a i)) ≠ N.softwired) ≤
      (((4 * Fintype.card X - 3) * 2^k : ℕ) : ℝ) * Real.exp (-(m : ℝ) * (α*β)) ∧
    ∀ (b : ℕ) (D : (Fin m → Ω) → Fin m → Finset (Finset X)),
      (∀ a, changeCount (fun i => R i (a i)) (D a) ≤ b) → 2 * (b : ℝ) < m * (α*β) →
      productMass w (fun a => recovered b (D a) ≠ N.softwired) ≤
        (((4 * Fintype.card X - 3) * 2^k : ℕ) : ℝ) * risk m (α*β) b := by
  exact Proof.sampled_clusters N hN k level w sw nonneg total legal α β hα hβ law R showing

theorem unrevealed_bits_lower (m g : ℕ) (η : ℝ) (hη : 0 < η ∧ η ≤ 1 / 2)
    (estimate : (Fin m → Fin g → Option Bool) → (Fin g → Bool)) :
    ∃ bits : Fin g → Bool,
      eventMass (flagMass η) (fun flags => estimate (reveal bits flags) = bits)
        ≤ (1 - (1 - η) ^ m / 2) ^ g := by
  exact Proof.unrevealed_bits_lower m g η hη estimate

theorem pendant_networks (g : ℕ) (hg : 0 < g) :
    ∃ (family : (Fin g → Bool) → Network (Fin (g-1) ⊕ Fin g × Fin 7) (Fin g × Fin 3))
      (choose : (Fin g → Bool) → (Fin (g-1) ⊕ Fin g × Fin 7) → (Fin (g-1) ⊕ Fin g × Fin 7)),
      (∀ r, (family r).binaryTreeChild ∧ (family r).levelAtMost 1 ∧
        (∃ τ, (family r).temporal τ) ∧
        (∀ v, (family r).retic v ↔ ∃ i, v = .inr (i,3)) ∧
        (∀ a, (family r).legalSwitch (choose a))) ∧
      (∀ a i, choose a (.inr (i,3)) = .inr (i,if a i then 1 else 2)) ∧
      (∀ r z, (family r).isomorphic (family z) → r = z) ∧
      ∀ (m : ℕ) (η : ℝ), 0 < η ∧ η ≤ 1 / 2 →
        (∑ a : Flags m g, flagMass η a) = 1 ∧
        ∀ estimate : (Fin m → Finset (Finset (Fin g × Fin 3))) → Fin g → Bool,
          ∃ r, eventMass (flagMass η) (fun a : Flags m g =>
            estimate (fun i => (family r).projectedClusters (choose (a i)) univ) = r)
            ≤ (1 - (1 - η)^m / 2)^g := by
  exact Proof.pendant_networks g hg

theorem sample_necessity (g m : ℕ) (hg : 0 < g) (η δ : ℝ)
    (hη : 0 < η ∧ η ≤ 1 / 2) (hδ : 0 < δ ∧ δ ≤ 1 / 4)
    (high : 1 - δ ≤ (1 - (1 - η)^m / 2)^g) :
    Real.log (3 * g / (8 * δ)) / (-Real.log (1-η)) ≤ m ∧
    Real.log (3 * g / (8 * δ)) / (2 * η) ≤
      Real.log (3 * g / (8 * δ)) / (-Real.log (1-η)) := by
  exact Proof.sample_necessity g m hg η δ hη hδ high

theorem corrupted_networks (g : ℕ) (hg : 0 < g) :
    ∃ (family : (Fin g → Bool) → Network (Fin (g-1) ⊕ Fin g × Fin 7) (Fin g × Fin 3))
      (choose : (Fin g → Bool) → (Fin (g-1) ⊕ Fin g × Fin 7) → (Fin (g-1) ⊕ Fin g × Fin 7)),
      (∀ r, (family r).binaryTreeChild ∧ (family r).levelAtMost 1 ∧
        (∃ τ, (family r).temporal τ) ∧
        (∀ v, (family r).retic v ↔ ∃ i, v = .inr (i,3)) ∧
        (∀ a, (family r).legalSwitch (choose a))) ∧
      (∀ a i, choose a (.inr (i,3)) = .inr (i,if a i then 1 else 2)) ∧
      (∀ r z, (family r).isomorphic (family z) → r = z) ∧
      ∀ (m b : ℕ) (η : ℝ), 0 < η ∧ η ≤ 1/2 →
      ∀ (loss : (Fin g → Bool) → (Fin m → Finset (Finset (Fin g × Fin 3))) → ℝ),
      (∀ r y, 0 ≤ loss r y) → (∀ r s, r ≠ s → ∀ y, 1 ≤ loss r y + loss s y) →
      ∃ r, ∃ A : (Fin m → Finset (Finset (Fin g × Fin 3))) → Fin m → Finset (Finset (Fin g × Fin 3)),
        (∀ x, changeCount x (A x) ≤ b ∧ ∀ i, x i = A x i ∨
          ∃ s a, A x i = (family s).projectedClusters (choose a) univ) ∧
        (1 - (1-sparseTail m η b)^g)/2 ≤
          ∑ a : Flags m g, flagMass η a *
            loss r (A (fun i => (family r).projectedClusters (choose (a i)) univ)) := by
  exact Proof.corrupted_networks g hg

theorem tail_scale (m g b : ℕ) (η : ℝ) (hη : 0 < η ∧ η ≤ 1/2) :
    min 1 ((g:ℝ)*sparseTail m η b) / 4 ≤ (1 - (1-sparseTail m η b)^g)/2 := by
  exact Proof.tail_scale m g b η hη

end SampledNetworkChallenge
