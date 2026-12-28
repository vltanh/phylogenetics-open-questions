module

public import MuFingerprint.Defs
public import MuFingerprint.ArcDefs
public import MuFingerprint.TripDefs
public import MuFingerprint.RankDefs

@[expose] public section
namespace MuFingerprintChallenge
open MuFingerprint
open Relation
open scoped BigOperators

theorem pathCount_new {α : Type*} [DecidableEq α] [Fintype α] {n : ℕ} (N : Network α n)
    (mark : Option α) (children : Finset (Fin n)) (a : α) :
    pathCount (.snoc N mark children) (Fin.last n) a =
      (if mark = some a then 1 else 0) + ∑ c ∈ children, pathCount N c a := by
  sorry

theorem count_eq_eval {α : Type*} [DecidableEq α] [Fintype α] {n : ℕ} (N : Network α n) (i : Fin n) (a : α) :
    pathCount N i a = eval N (fun b => if b = a then 1 else 0) i := by
  sorry

theorem eval_eq_linearHash {α : Type*} [DecidableEq α] [Fintype α] {n : ℕ}
    (N : Network α n) (w : α → ℤ) (i : Fin n) :
    eval N w i = linearHash (pathCount N i) w := by
  sorry

theorem mass_eq_total_paths {α : Type*} [DecidableEq α] [Fintype α] {n : ℕ}
    (N : Network α n) (i : Fin n) :
    eval N (fun _ => (1 : ℕ)) i = ∑ a, pathCount N i a := by
  sorry

theorem mass_bound {α : Type*} [DecidableEq α] [Fintype α] {n : ℕ} (N : Network α n) (i : Fin n) :
    eval N (fun _ => (1 : ℕ)) i ≤ 2 ^ i.val := by
  sorry

theorem scalar_bound_by_mass {α : Type*} [DecidableEq α] [Fintype α] {n Q : ℕ} (N : Network α n) (w : Sample α Q)
    (i : Fin n) :
    eval N (fun a => (w a).val) i ≤ (Q - 1) * eval N (fun _ => (1 : ℕ)) i := by
  sorry

theorem scalar_bound {α : Type*} [DecidableEq α] [Fintype α] {n Q : ℕ} (N : Network α n) (w : Sample α Q)
    (i : Fin n) : eval N (fun a => (w a).val) i ≤ (Q - 1) * 2 ^ i.val := by
  sorry

theorem additionTrace_length {α : Type*} [DecidableEq α] [Fintype α] {n : ℕ} (N : Network α n) :
    (additionTrace N).length = edgeCount N := by
  sorry

theorem scalar_collision_count {α : Type*} [DecidableEq α] [Fintype α] {Q : ℕ} (v u : Vector α) (hne : v ≠ u) :
    (scalarCollisions Q v u).card * Q ≤ Q ^ Fintype.card α := by
  sorry

theorem pair_collision_count {α : Type*} [DecidableEq α] [Fintype α] (Q t : ℕ) (v u : Vector α) :
    (pairCollisions Q t v u).card * Q ^ t ≤ (Q ^ Fintype.card α) ^ t := by
  sorry

theorem bad_sample_count {α : Type*} [DecidableEq α] [Fintype α] {M : ℕ} (Q t : ℕ) (v : Fin M → Vector α) :
    (badSamples Q t v).card * Q ^ t ≤ M.choose 2 * (Q ^ Fintype.card α) ^ t := by
  sorry

theorem distance_eq_symmetric_difference {β : Type*} [DecidableEq β] (s t : Multiset β) :
    distance s t = (s - t).card + (t - s).card := by
  sorry

theorem distance_map_le {β : Type*} {γ : Type*} [DecidableEq β] [DecidableEq γ] (s t : Multiset β) (f : β → γ) :
    distance (s.map f) (t.map f) ≤ distance s t := by
  sorry

theorem distance_map_eq_of_injOn {β : Type*} {γ : Type*} [DecidableEq β] [DecidableEq γ] (s t : Multiset β) (f : β → γ)
    (hf : Set.InjOn f {x | x ∈ s ∨ x ∈ t}) :
    distance (s.map f) (t.map f) = distance s t := by
  sorry

theorem distance_refinement {β : Type*} {γ : Type*} {η : Type*} [DecidableEq β] [DecidableEq γ] [DecidableEq η] (s t : Multiset β) (h : β → γ) (p : γ → η) :
    distance (s.map (p ∘ h)) (t.map (p ∘ h)) ≤ distance (s.map h) (t.map h) := by
  sorry

theorem estimate_le_true {α : Type*} [DecidableEq α] [Fintype α] {m n Q t : ℕ} (N : Network α m) (N' : Network α n)
    (W : Fin t → Sample α Q) : estimatedDistance N N' W ≤ muDistance N N' := by
  sorry

theorem estimate_refines {α : Type*} [DecidableEq α] [Fintype α] {m n Q s t : ℕ} (N : Network α m) (N' : Network α n)
    (W : Fin t → Sample α Q) (ρ : Fin s → Fin t) :
    estimatedDistance N N' (fun j => W (ρ j)) ≤ estimatedDistance N N' W := by
  sorry

theorem computedSketches_eq {α : Type*} [DecidableEq α] [Fintype α] {n Q t : ℕ} (N : Network α n)
    (W : Fin t → Sample α Q) :
    computedSketches N W = (vectors N).map (fun v => fingerprint v W) := by
  sorry

theorem computed_le_true {α : Type*} [DecidableEq α] [Fintype α] {m n Q t : ℕ} (N : Network α m) (N' : Network α n)
    (W : Fin t → Sample α Q) : computedDistance N N' W ≤ muDistance N N' := by
  sorry

theorem exact_of_not_bad {α : Type*} [DecidableEq α] [Fintype α] {m n Q t : ℕ} (N : Network α m) (N' : Network α n)
    (W : Fin t → Sample α Q) (hW : W ∉ badSamples Q t (jointFamily N N')) :
    computedDistance N N' W = muDistance N N' := by
  sorry

theorem network_failure_count {α : Type*} [DecidableEq α] [Fintype α] {m n : ℕ} (N : Network α m) (N' : Network α n)
    (Q t : ℕ) :
    (failureSamples N N' Q t).card * Q ^ t ≤
      (m + n).choose 2 * (Q ^ Fintype.card α) ^ t := by
  sorry

theorem network_failure_probability {α : Type*} [DecidableEq α] [Fintype α] {m n : ℕ} (N : Network α m) (N' : Network α n)
    (Q t : ℕ) (hQ : 0 < Q) :
    ((failureSamples N N' Q t).card : ℚ) /
        ((Q ^ Fintype.card α) ^ t : ℕ) ≤
      ((m + n).choose 2 : ℚ) / (Q ^ t : ℕ) := by
  sorry

theorem computed_refines {α : Type*} [DecidableEq α] [Fintype α] {m n Q s t : ℕ} (N : Network α m) (N' : Network α n)
    (W : Fin t → Sample α Q) (ρ : Fin s → Fin t) :
    computedDistance N N' (fun j => W (ρ j)) ≤ computedDistance N N' W := by
  sorry

theorem modular_eval_eq {α : Type*} [DecidableEq α] [Fintype α] {n p : ℕ} (N : Network α n) (w : α → Fin p) (i : Fin n) :
    eval N (fun a => ((w a).val : ZMod p)) i = modularHash p (pathCount N i) w := by
  sorry

theorem pathCount_le_power {α : Type*} [DecidableEq α] [Fintype α] {n M : ℕ} (N : Network α n) (hn : n ≤ M)
    (i : Fin n) (a : α) : pathCount N i a ≤ 2 ^ M := by
  sorry

theorem prime_divisor_count {D M : ℕ} (hD : 0 < D) (hbound : D ≤ 2 ^ M) :
    D.primeFactors.card ≤ M := by
  sorry

theorem fixed_prime_collision_count {α : Type*} [DecidableEq α] [Fintype α] (P : PrimePool) (q : PrimeIndex P)
    (v u : Vector α) (a : α) (ha : (v a : ZMod q.val) - (u a : ZMod q.val) ≠ 0) :
    (fixedPrimeCollisions P q v u).card * q.val ≤ Fintype.card (PoolWeights α P) := by
  sorry

theorem prime_scalar_collision_count {α : Type*} [DecidableEq α] [Fintype α] (P : PrimePool) {M : ℕ}
    (hsize : 4 * M ≤ P.primes.card) (v u : Vector α) (hne : v ≠ u)
    (hv : ∀ a, v a ≤ 2 ^ M) (hu : ∀ a, u a ≤ 2 ^ M) :
    (primeScalarCollisions P v u).card * 2 ≤ Fintype.card (PrimeSample α P) := by
  sorry

theorem modular_computed_eq {α : Type*} [DecidableEq α] [Fintype α] (P : PrimePool) {n t : ℕ} (N : Network α n)
    (W : Fin t → PrimeSample α P) :
    modularComputedSketches P N W = (vectors N).map (fun v => primeFingerprint P v W) := by
  sorry

theorem modular_computed_le {α : Type*} [DecidableEq α] [Fintype α] (P : PrimePool) {m n t : ℕ} (N : Network α m) (N' : Network α n)
    (W : Fin t → PrimeSample α P) : modularComputedDistance P N N' W ≤ muDistance N N' := by
  sorry

theorem modular_exact_of_not_bad {α : Type*} [DecidableEq α] [Fintype α] (P : PrimePool) {m n t : ℕ} (N : Network α m) (N' : Network α n)
    (W : Fin t → PrimeSample α P) (hW : W ∉ primeBadSamples P t (jointFamily N N')) :
    modularComputedDistance P N N' W = muDistance N N' := by
  sorry

theorem modular_network_failure_count {α : Type*} [DecidableEq α] [Fintype α] (P : PrimePool) {m n : ℕ}
    (N : Network α m) (N' : Network α n) (hsize : 4 * (m + n) ≤ P.primes.card) (t : ℕ) :
    (modularFailureSamples P N N' t).card * 2 ^ t ≤
      (m + n).choose 2 * Fintype.card (PrimeSample α P) ^ t := by
  sorry

theorem modular_network_failure_probability {α : Type*} [DecidableEq α] [Fintype α] (P : PrimePool) {m n : ℕ}
    (N : Network α m) (N' : Network α n) (hsize : 4 * (m + n) ≤ P.primes.card)
    (hP : 0 < P.primes.card) (t : ℕ) :
    ((modularFailureSamples P N N' t).card : ℚ) /
      (Fintype.card (PrimeSample α P) ^ t : ℕ) ≤ ((m + n).choose 2 : ℚ) / (2 ^ t : ℕ) := by
  sorry

theorem modular_computed_refines {α : Type*} [DecidableEq α] [Fintype α] (P : PrimePool) {m n s t : ℕ}
    (N : Network α m) (N' : Network α n) (W : Fin t → PrimeSample α P) (ρ : Fin s → Fin t) :
    modularComputedDistance P N N' (fun j => W (ρ j)) ≤ modularComputedDistance P N N' W := by
  sorry

theorem modular_scalar_bound {α : Type*} [DecidableEq α] [Fintype α] (P : PrimePool) {n : ℕ} (N : Network α n)
    (s : PrimeSample α P) (i : Fin n) :
    (eval N (fun a => ((s.2 s.1 a).val : ZMod s.1.val)) i).val < s.1.val := by
  sorry

theorem prime_supply_quadratic (M : ℕ) :
    4 * (M + 1) ≤ Nat.primeCounting (256 * (M + 1) ^ 2) := by
  sorry

theorem exists_small_prime_pool (M : ℕ) :
    ∃ P : PrimePool, P.primes.card = 4 * M + 3 ∧
      ∀ p ∈ P.primes, p ≤ 256 * (M + 1) ^ 2 := by
  sorry

theorem prime_supply_quasilinear (M k : ℕ) (hk : 1 ≤ k)
    (hM : M + 1 ≤ 2 ^ k) (hkPow : k ≤ 2 ^ k) :
    8 * (M + 1) ≤ Nat.primeCounting (64 * (M + 1) * k) := by
  sorry

theorem prime_supply_bitlength (M : ℕ) :
    8 * (M + 1) ≤ Nat.primeCounting (64 * (M + 1) * Nat.size (M + 1)) := by
  sorry

theorem exists_fast_prime_pool (M : ℕ) :
    ∃ P : PrimePool, P.primes.card = 4 * M + 3 ∧
      ∀ p ∈ P.primes, p ≤ 64 * (M + 1) * Nat.size (M + 1) := by
  sorry

theorem vertex_step {X : Type*} {n : ℕ} (N : Network X n) (x z : Fin n) :
    nodeCount N x z = (if x = z then 1 else 0) + ∑ y ∈ succs N x, nodeCount N y z := by
  sorry

theorem marked_at {X : Type*} [DecidableEq X] {n : ℕ} (N : Network X n)
    (x z : Fin n) (i : X) (mark : ∀ v, markAt N v = some i ↔ v = z) :
    pathCount N x i = nodeCount N x z := by
  sorry

theorem unique_parent {X : Type*} {n : ℕ} (N : Network X n) (r z : Fin n)
    (only : ∀ v, z ∈ succs N v ↔ v = r) (x : Fin n) :
    nodeCount N x z = nodeCount N x r + if x = z then 1 else 0 := by
  sorry

open scoped Classical in
theorem tail_counts {V : Type*} (paths : V → V → ℕ) (x r : V) (l : List V) (y : V)
    (chain : TailChain paths r l y) (distinct : l.Nodup) :
    paths x y = paths x r + if x ∈ l then 1 else 0 := by
  sorry

theorem forest_profile {X G V : Type*} (L : Layout X G)
    (paths : V → V → ℕ) (root : G → V) (leaf : X → V) (tail : X → List V)
    (chain : ∀ i, TailChain paths (root (L.group i)) (tail i) (leaf i))
    (distinct : ∀ i, (tail i).Nodup) (x : V)
    (interval : ∀ g, ∃ a b : ℤ, ∀ i, L.group i = g →
      (x ∈ tail i ↔ a ≤ L.pos i ∧ L.pos i ≤ b)) :
    Profiled L (fun i => paths x (leaf i)) := by
  sorry

theorem row_form {X G : Type*} [DecidableEq X] (L : Layout X G) {n : ℕ}
    (N : Network X n) (A : Forest N L) (x : Fin n) : Profiled L (pathCount N x) := by
  sorry

theorem interval_moments {X : Type*} (A : Finset X) (v w : Vector X) (p : X → ℤ)
    (m a b : ℤ) (interval : ∀ i ∈ A,
      (v i : ℤ) = m + if a ≤ p i ∧ p i ≤ b then 1 else 0)
    (mass : ∑ x ∈ A, (v x : ℤ) = ∑ x ∈ A, (w x : ℤ))
    (first : ∑ x ∈ A, (v x : ℤ) * p x = ∑ x ∈ A, (w x : ℤ) * p x)
    (second : ∑ x ∈ A, (v x : ℤ) * (p x)^2 = ∑ x ∈ A, (w x : ℤ) * (p x)^2) :
    (∑ x ∈ A, (v x : ℤ)^2) ≤ ∑ x ∈ A, (w x : ℤ)^2 ∧
    ((∑ x ∈ A, (v x : ℤ)^2) = ∑ x ∈ A, (w x : ℤ)^2 → ∀ i ∈ A, v i = w i) := by
  sorry

theorem across_layout {X G : Type*} [Fintype X] [Fintype G] [DecidableEq G]
    (L : Layout X G) (v w : Vector X) (hv : Profiled L v)
    (he : moment L v = moment L w) :
    energy v ≤ energy w ∧ (energy v = energy w → v = w) := by
  sorry

theorem pair_of_layouts {X G H : Type*} [Fintype X] [Fintype G] [Fintype H]
    [DecidableEq G] [DecidableEq H] (L : Layout X G) (R : Layout X H) (v w : Vector X)
    (hv : Profiled L v ∨ Profiled R v) (hw : Profiled L w ∨ Profiled R w)
    (e : (moment L v, moment R v) = (moment L w, moment R w)) :
    v = w := by
  sorry

theorem sweep_moment {X G : Type*} [Fintype X] [DecidableEq X] [DecidableEq G]
    (L : Layout X G) {n : ℕ} (N : Network X n) (i : Fin n) :
    sweep L N i = moment L (pathCount N i) := by
  sorry

theorem exact_distance {X G H : Type*} [Fintype X] [DecidableEq X] [Fintype G]
    [DecidableEq G] [Fintype H] [DecidableEq H] (L : Layout X G) (R : Layout X H)
    {m n : ℕ} (N : Network X m) (N' : Network X n)
    (left : ∀ i, Profiled L (pathCount N i)) (right : ∀ j, Profiled R (pathCount N' j)) :
    distance (signatures L R N) (signatures L R N') = muDistance N N' := by
  sorry

theorem forest_distance {X G H : Type*} [Fintype X] [DecidableEq X] [Fintype G]
    [DecidableEq G] [Fintype H] [DecidableEq H] (L : Layout X G) (R : Layout X H)
    {m n : ℕ} (N : Network X m) (N' : Network X n)
    (A : Forest N L) (B : Forest N' R) :
    distance (signatures L R N) (signatures L R N') = muDistance N N' := by
  sorry

theorem through_recurrence {V : Type*} (F : Flow V) (x y : V) (ny : y ≠ F.root) :
    Through F x y ↔ x = y ∨ ∀ w, F.arc w y → Through F x w := by
  sorry

theorem through_reaches {V : Type*} (F : Flow V) (x y : V) (h : Through F x y) :
    ReflTransGen F.arc x y := by
  sorry

theorem through_order {V : Type*} (F : Flow V) (x y z : V)
    (hx : Through F x z) (hy : Through F y z) (le : F.rank x ≤ F.rank y) :
    Through F x y := by
  sorry

theorem parent_exists {V : Type*} [Fintype V] (F : Flow V) : ∃ d, DomParent F d := by
  sorry

theorem dominator_tree {V : Type*} (F : Flow V) (d : V → V) (hd : DomParent F d)
    (x y : V) :
    Through F x y ↔ ReflTransGen (DomLink F d) x y := by
  sorry

theorem mask_pass {V X : Type*} [Fintype V] (E : V → V → Prop) (rank : V → ℕ)
    (he : ∀ x y, E x y → rank x < rank y) (leaf : X → V) (m : V → X → Prop)
    (hm : MaskPass E leaf m) (v : V) (i : X) :
    m v i ↔ ReflTransGen E v (leaf i) := by
  sorry

theorem pair_correct {V X : Type*} [Fintype V] (F : Flow V) (d : V → V)
    (hd : DomParent F d) (leaf : X → V) (r s : V → X → Prop)
    (hr : MaskPass F.arc leaf r) (hs : MaskPass (DomLink F d) leaf s) (v : V) :
    keyPair r s v = ((fun i => tripartition F leaf v i ≠ 2),
      (fun i => tripartition F leaf v i = 0)) := by
  sorry

theorem trip_distance {V W X : Type*} [Fintype V] [Fintype W]
    (F : Flow V) (G : Flow W) (d : V → V) (d' : W → W)
    (hd : DomParent F d) (hd' : DomParent G d') (l : X → V) (l' : X → W)
    (r s : V → X → Prop) (r' s' : W → X → Prop)
    (hr : MaskPass F.arc l r) (hs : MaskPass (DomLink F d) l s)
    (hr' : MaskPass G.arc l' r') (hs' : MaskPass (DomLink G d') l' s')
    (c : V → ℕ) (c' : W → ℕ) (ok : V → Prop) (ok' : W → Prop) :
    tripRate c c' ok ok' (keyPair r s) (keyPair r' s') =
    tripRate c c' ok ok' (tripartition F l) (tripartition G l') := by
  sorry

theorem rank_exact {V I A : Type*} (key : V → I → A) (step : (V → ℕ) → (V → A) → V → ℕ)
    (h : Ranked key step) (order : List I) (cover : ∀ i, i ∈ order) (u v : V) :
    streamRank key step order (fun _ => 0) u = streamRank key step order (fun _ => 0) v ↔
    key u = key v := by
  sorry

end MuFingerprintChallenge
