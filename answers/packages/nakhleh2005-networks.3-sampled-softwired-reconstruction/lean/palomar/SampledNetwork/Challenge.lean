module

public import Mathlib.Tactic
public import Mathlib.Analysis.SpecialFunctions.Exp

set_option autoImplicit false

@[expose] public section

open scoped BigOperators

namespace SampledNetwork

noncomputable section

variable {V X : Type} [Fintype V] [DecidableEq V] [Fintype X] [DecidableEq X]

structure Network (V X : Type) [Fintype V] where
  arc : V → V → Prop
  root : V
  leaf : X ↪ V

def reach (arc : V → V → Prop) (u v : V) : Prop :=
  u = v ∨ Relation.TransGen arc u v

def Network.indegree (N : Network V X) (v : V) : ℕ := by
  classical
  exact (Finset.univ.filter (fun u => N.arc u v)).card

def Network.outdegree (N : Network V X) (u : V) : ℕ := by
  classical
  exact (Finset.univ.filter (N.arc u)).card

def Network.retic (N : Network V X) (v : V) : Prop :=
  N.indegree v = 2

def Network.binaryTreeChild (N : Network V X) : Prop :=
  (∀ v, ¬Relation.TransGen N.arc v v) ∧
  (∀ v, reach N.arc N.root v) ∧
  N.indegree N.root = 0 ∧ N.outdegree N.root = 2 ∧
  (∀ v, N.outdegree v = 0 ↔ ∃ x, N.leaf x = v) ∧
  (∀ x, N.indegree (N.leaf x) = 1) ∧
  (∀ v, v ≠ N.root → 0 < N.outdegree v →
    (N.indegree v = 1 ∧ N.outdegree v = 2) ∨
    (N.indegree v = 2 ∧ N.outdegree v = 1)) ∧
  (∀ v, 0 < N.outdegree v → ∃ w, N.arc v w ∧ N.indegree w = 1)

/-- Binary networks with a tree edge at each branching vertex. -/
def Network.binary (N : Network V X) : Prop :=
  (∀ v, ¬Relation.TransGen N.arc v v) ∧
  (∀ v, reach N.arc N.root v) ∧
  N.indegree N.root = 0 ∧ N.outdegree N.root = 2 ∧
  (∀ v, N.outdegree v = 0 ↔ ∃ x, N.leaf x = v) ∧
  (∀ x, N.indegree (N.leaf x) = 1) ∧
  (∀ v, v ≠ N.root → 0 < N.outdegree v →
    (N.indegree v = 1 ∧ N.outdegree v = 2) ∨
    (N.indegree v = 2 ∧ N.outdegree v = 1)) ∧
  (∀ v, ¬N.retic v → 0 < N.outdegree v → ∃ w, N.arc v w ∧ N.indegree w = 1)

def Network.bridge (N : Network V X) (u v : V) : Prop :=
  N.arc u v ∧ ¬reach
    (fun a b => (N.arc a b ∨ N.arc b a) ∧ (a, b) ≠ (u, v) ∧ (b, a) ≠ (u, v)) u v

/-- In a binary network, each nonsingleton component of the nonbridge edges is a blob. -/
def Network.block (N : Network V X) (v : V) : Finset V := by
  classical
  exact Finset.univ.filter (reach (fun a b =>
    (N.arc a b ∧ ¬N.bridge a b) ∨ (N.arc b a ∧ ¬N.bridge b a)) v)

def Network.blocks (N : Network V X) : Finset (Finset V) :=
  Finset.univ.image N.block

def Network.levelAtMost (N : Network V X) (k : ℕ) : Prop := by
  classical
  exact ∀ B ∈ N.blocks, (B.filter N.retic).card ≤ k

def Network.legalSwitch (N : Network V X) (s : V → V) : Prop :=
  ∀ v, N.retic v → N.arc (s v) v

def Network.switchArcs (N : Network V X) (s : V → V) (u v : V) : Prop :=
  N.arc u v ∧ (N.retic v → s v = u)

def Network.projectedClusters (N : Network V X) (s : V → V) (S : Finset X) :
    Finset (Finset X) := by
  classical
  exact ((Finset.univ : Finset V).image (fun v =>
    S.filter (fun x => reach (N.switchArcs s) v (N.leaf x)))).filter
      (fun C => C.Nonempty ∧ C ≠ S)

def Network.softwired (N : Network V X) : Finset (Finset X) := by
  classical
  exact Finset.univ.filter
    (fun C => ∃ s, N.legalSwitch s ∧ C ∈ N.projectedClusters s Finset.univ)

def Network.selectedOutlets (N : Network V X) (B : Finset V) (S : Finset X) :
    Finset (V × V) := by
  classical
  exact Finset.univ.filter (fun e =>
    e.1 ∈ B ∧ N.bridge e.1 e.2 ∧ ∃ x ∈ S, reach N.arc e.2 (N.leaf x))

def Network.activeBlocks (N : Network V X) (S : Finset X) : Finset (Finset V) :=
  N.blocks.filter (fun B => 1 < B.card ∧ 3 ≤ (N.selectedOutlets B S).card)

def Network.restrictions (N : Network V X) (S : Finset X) :
    Finset (Finset (Finset X)) := by
  classical
  exact (Finset.univ.filter N.legalSwitch).image
    (fun s => N.projectedClusters s S)

def eventMass {Ω : Type} [Fintype Ω] (w : Ω → ℝ) (event : Ω → Prop) : ℝ := by
  classical
  exact ∑ x ∈ Finset.univ.filter event, w x

def productMass {m : ℕ} {Ω : Type} [Fintype Ω]
    (w : Fin m → Ω → ℝ) (event : (Fin m → Ω) → Prop) : ℝ :=
  eventMass (fun sample => ∏ i, w i (sample i)) event

def countIn {m : ℕ} {P : Type} [DecidableEq P]
    (records : Fin m → Finset P) (p : P) : ℕ :=
  (Finset.univ.filter (fun i => p ∈ records i)).card

def changeCount {m : ℕ} {P : Type} [DecidableEq P]
    (base changed : Fin m → Finset P) : ℕ :=
  (Finset.univ.filter (fun i => base i ≠ changed i)).card

def recovered {m : ℕ} {P : Type} [Fintype P] [DecidableEq P]
    (b : ℕ) (records : Fin m → Finset P) : Finset P :=
  Finset.univ.filter (fun p => b < countIn records p)

abbrev Flags (m g : ℕ) := Fin m → Fin g → Bool

def reveal {m g : ℕ} (bits : Fin g → Bool) (flags : Flags m g) :
    Fin m → Fin g → Option Bool :=
  fun i j => if flags i j then some (bits j) else none

def flagMass {m g : ℕ} (η : ℝ) (flags : Flags m g) : ℝ :=
  ∏ i, ∏ j, if flags i j then η else (1 - η)

variable {W : Type} [Fintype W]

def Network.temporal (N : Network V X) (τ : V → ℕ) : Prop :=
  ∀ u v, N.arc u v → if N.indegree v = 2 then τ u = τ v else τ u < τ v

def Network.isomorphic (N : Network V X) (M : Network W X) : Prop :=
  ∃ f : V ≃ W, f N.root = M.root ∧ (∀ i, f (N.leaf i) = M.leaf i) ∧
    ∀ u v, N.arc u v ↔ M.arc (f u) (f v)

def Network.localStates (N : Network V X) (B : Finset V) : Finset (V → V) := by
  classical
  exact (Finset.univ.filter N.legalSwitch).image
    (fun s v => if v ∈ B ∧ N.retic v then s v else v)

def Network.patterns (N : Network V X) (s : V → V) :
    Finset (Finset X × Finset (Finset X)) :=
  ((Finset.univ : Finset (Finset X)).filter fun S => 3 ≤ S.card ∧ S.card ≤ 4).image
    fun S => (S, N.projectedClusters s S)

def Network.support (N : Network V X) : Finset (Finset X × Finset (Finset X)) := by
  classical
  exact (Finset.univ.filter N.legalSwitch).biUnion N.patterns

def Network.activeStates (N : Network V X) : Finset (Finset V × (V → V)) := by
  classical
  exact (N.activeBlocks Finset.univ).biUnion fun B =>
    (N.localStates B).image (fun r => (B, r))

def Network.wired (N : Network V X) (v : V) : Finset X := by
  classical
  exact Finset.univ.filter (fun i => reach N.arc v (N.leaf i))

def Network.hierarchy (N : Network V X) : Finset (Finset X) :=
  Finset.univ.image N.wired

def Network.report (N : Network V X) (s : V → V) : Finset (Finset X) :=
  insert Finset.univ (N.projectedClusters s Finset.univ)

def Network.cooccurs (N : Network V X) (C D : Finset X) :=
  ∃ s, N.legalSwitch s ∧ C ∈ N.report s ∧ D ∈ N.report s

def Network.skeletonArc (N : Network V X) (u v : V) :=
  ¬N.retic u ∧ ¬N.retic v ∧ ∃ z, Relation.ReflTransGen
    (fun x y => N.arc x y ∧ N.retic y) u z ∧ N.arc z v

def Network.skeletonIso (N : Network V X) (M : Network W X) :=
  ∃ f : {v // ¬N.retic v} ≃ {w // ¬M.retic w},
    (∀ v, v.val = N.root ↔ (f v).val = M.root) ∧
    (∀ v i, v.val = N.leaf i ↔ (f v).val = M.leaf i) ∧
    ∀ u v, N.skeletonArc u.val v.val ↔ M.skeletonArc (f u).val (f v).val

abbrev Duo (X : Type) := Finset X × Finset X

def Network.pairs (N : Network V X) (s : V → V) : Finset (Duo X) :=
  (N.report s) ×ˢ (N.report s)

def Network.required (N : Network V X) : Finset (Duo X) := by
  classical
  exact ((Finset.univ : Finset (V × V)).filter (fun e => N.arc e.1 e.2)).image
    fun e => (N.wired e.1,N.wired e.2)

def Network.possible (N : Network V X) : Finset (Duo X) := by
  classical
  exact Finset.univ.filter fun e => N.cooccurs e.1 e.2

def maximalPair (Q : Finset (Duo X)) (C D : Finset X) : Prop :=
  D ⊂ C ∧ (C,D) ∈ Q ∧ ∀ E, E ⊂ C → D ⊆ E → (C,E) ∈ Q → E = D

def decode (Q : Finset (Duo X)) : Finset (Finset X) := by
  classical
  exact Finset.univ.filter (reach (maximalPair Q) Finset.univ)

def Network.marginal {Ω : Type} [Fintype Ω] {m : ℕ} (N : Network V X)
    (w : Fin m → Ω → ℝ) (sw : Fin m → Ω → V → V) (β : ℝ) : Prop :=
  ∀ B ∈ N.blocks, 1 < B.card → ∀ s, N.legalSwitch s → ∀ i,
    β ≤ eventMass (w i) (fun x => ∀ v ∈ B, N.retic v → s v = sw i x v)

def retain {Ω P : Type} [Fintype Ω] {m : ℕ} (w : Fin m → Ω → ℝ)
    (source record : Fin m → Ω → Finset P) (α : ℝ) : Prop :=
  (∀ i x, record i x ⊆ source i x) ∧
    ∀ p i, α * eventMass (w i) (fun x => p ∈ source i x) ≤
      eventMass (w i) (fun x => p ∈ record i x)

def risk (m : ℕ) (β : ℝ) (b : ℕ) :=
  Real.exp (-((m : ℝ) * β - 2 * (b : ℝ)) ^ 2 / (2 * (m : ℝ) * β))

/-- Probability of at most twice the replacement budget in independent trials. -/
def sparseTail (m : ℕ) (γ : ℝ) (b : ℕ) :=
  eventMass (fun a : Fin m → Bool => ∏ i, if a i then γ else 1 - γ)
    (fun a => (Finset.univ.filter (fun i => a i = true)).card ≤ 2*b)

end

end SampledNetwork

namespace SampledNetworkChallenge
open SampledNetwork Finset Relation
open scoped BigOperators

theorem decode_pairs {V X : Type} [Fintype V] [Fintype X] [DecidableEq X]
    (N : Network V X) (hN : N.binary) (τ : V → ℕ) (ht : N.temporal τ)
    (Q : Finset (Duo X)) (lo : N.required ⊆ Q) (up : Q ⊆ N.possible) :
    decode Q = N.hierarchy := by
  sorry

theorem compressed_identification {V W X : Type} [Fintype V] [Fintype W]
    [Fintype X] [DecidableEq X] (N : Network V X) (M : Network W X)
    (hn : N.binary) (hm : M.binary) (τ : V → ℕ) (σ : W → ℕ)
    (tn : N.temporal τ) (tm : M.temporal σ) (eq : N.hierarchy = M.hierarchy) :
    N.skeletonIso M := by
  sorry

theorem displays_iff {V W X : Type} [Fintype V] [DecidableEq V]
    [Fintype W] [DecidableEq W] [Fintype X] [DecidableEq X]
    (N : Network V X) (M : Network W X) (hn : N.binary) (hm : M.binary)
    (τ : V → ℕ) (σ : W → ℕ) (tn : N.temporal τ) (tm : M.temporal σ) :
    N.restrictions univ = M.restrictions univ ↔ N.skeletonIso M := by
  sorry

theorem stack_ambiguity :
    ∃ N M : Network (Fin 15) (Fin 5), N.binary ∧ M.binary ∧
      (∃ τ, N.temporal τ) ∧ (∃ σ, M.temporal σ) ∧
      N.restrictions univ = M.restrictions univ ∧ N.softwired = M.softwired ∧
      ¬N.isomorphic M := by
  sorry

theorem pooled_ambiguity :
    ∃ N M : Network (Fin 11) (Fin 4), N.binaryTreeChild ∧ M.binaryTreeChild ∧
      (∃ τ, N.temporal τ) ∧ (∃ σ, M.temporal σ) ∧ N.softwired = M.softwired ∧
      N.restrictions univ ≠ M.restrictions univ ∧ ¬N.isomorphic M := by
  sorry

theorem temporal_reconstruction {V W X : Type} [Fintype V] [DecidableEq V]
    [Fintype W] [DecidableEq W] [Fintype X] [DecidableEq X]
    (N : Network V X) (M : Network W X)
    (hN : N.binaryTreeChild) (hM : M.binaryTreeChild)
    (τ : V → ℕ) (σ : W → ℕ) (tN : N.temporal τ) (tM : M.temporal σ)
    (e : N.support = M.support) : N.isomorphic M := by
  sorry

theorem compatible_models {V W X : Type} [Fintype V] [DecidableEq V]
    [Fintype W] [DecidableEq W] [Fintype X] [DecidableEq X]
    (N : Network V X) (M : Network W X) (hn : N.binaryTreeChild) (hm : M.binaryTreeChild)
    (τ : V → ℕ) (σ : W → ℕ) (tn : N.temporal τ) (tm : M.temporal σ)
    (Q : Finset (Duo X)) (a : N.required ⊆ Q) (b : Q ⊆ N.possible)
    (c : M.required ⊆ Q) (d : Q ⊆ M.possible) : N.isomorphic M := by
  sorry

theorem local_switching {V X : Type} [Fintype V] [DecidableEq V]
    [Fintype X] [DecidableEq X] (N : Network V X) (hN : N.binaryTreeChild)
    (S : Finset X) (hS : S.Nonempty) (s t : V → V)
    (hs : N.legalSwitch s) (ht : N.legalSwitch t)
    (same : ∀ B ∈ N.activeBlocks S, ∀ v ∈ B, N.retic v → s v = t v) :
    N.projectedClusters s S = N.projectedClusters t S := by
  sorry

theorem count_local_restrictions {V X : Type} [Fintype V] [DecidableEq V]
    [Fintype X] [DecidableEq X] (N : Network V X) (hN : N.binaryTreeChild)
    (S : Finset X) (hS : S.Nonempty) (k : ℕ) (hk : N.levelAtMost k) :
    (N.activeBlocks S).card ≤ (S.card - 1) / 2 ∧
    (N.restrictions S).card ≤ 2 ^ (k * ((S.card - 1) / 2)) := by
  sorry

theorem local_cluster {V X : Type} [Fintype V] [DecidableEq V]
    [Fintype X] [DecidableEq X] (N : Network V X) (hN : N.binaryTreeChild)
    (C : Finset X) (hC : C ∈ N.softwired) :
    (∀ t, N.legalSwitch t → C ∈ N.projectedClusters t Finset.univ) ∨
    (∃ B ∈ N.blocks, 1 < B.card ∧ ∃ s, N.legalSwitch s ∧
      ∀ t, N.legalSwitch t → (∀ v ∈ B, N.retic v → s v = t v) →
        C ∈ N.projectedClusters t Finset.univ) := by
  sorry

theorem triple_projection {V X : Type} [Fintype V] [DecidableEq V]
    [Fintype X] [DecidableEq X] (N : Network V X) (hN : N.binaryTreeChild)
    (a b c : X) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    (∃ s, N.legalSwitch s ∧ ({a,b} : Finset X) ∈ N.projectedClusters s {a,b,c}) ↔
      ∃ C ∈ N.softwired, C ∩ ({a,b,c} : Finset X) = {a,b} := by
  sorry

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
  sorry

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
  sorry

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
  sorry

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
  sorry

theorem unrevealed_bits_lower (m g : ℕ) (η : ℝ) (hη : 0 < η ∧ η ≤ 1 / 2)
    (estimate : (Fin m → Fin g → Option Bool) → (Fin g → Bool)) :
    ∃ bits : Fin g → Bool,
      eventMass (flagMass η) (fun flags => estimate (reveal bits flags) = bits)
        ≤ (1 - (1 - η) ^ m / 2) ^ g := by
  sorry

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
  sorry

theorem sample_necessity (g m : ℕ) (hg : 0 < g) (η δ : ℝ)
    (hη : 0 < η ∧ η ≤ 1 / 2) (hδ : 0 < δ ∧ δ ≤ 1 / 4)
    (high : 1 - δ ≤ (1 - (1 - η)^m / 2)^g) :
    Real.log (3 * g / (8 * δ)) / (-Real.log (1-η)) ≤ m ∧
    Real.log (3 * g / (8 * δ)) / (2 * η) ≤
      Real.log (3 * g / (8 * δ)) / (-Real.log (1-η)) := by
  sorry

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
  sorry

theorem tail_scale (m g b : ℕ) (η : ℝ) (hη : 0 < η ∧ η ≤ 1/2) :
    min 1 ((g:ℝ)*sparseTail m η b) / 4 ≤ (1 - (1-sparseTail m η b)^g)/2 := by
  sorry

end SampledNetworkChallenge
