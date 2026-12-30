module

public import MuFingerprint.Modular
public import MuFingerprint.Arc
public import MuFingerprint.Triples
public import MuFingerprint.Ranks

@[expose] public section
namespace MuFingerprintChallenge
open MuFingerprint
open Relation
open scoped BigOperators

theorem pathCount_new {α : Type*} [DecidableEq α] [Fintype α] {n : ℕ} (N : Network α n)
    (mark : Option α) (children : Finset (Fin n)) (a : α) :
    pathCount (.snoc N mark children) (Fin.last n) a =
      (if mark = some a then 1 else 0) + ∑ c ∈ children, pathCount N c a := by
  exact MuFingerprint.pathCount_new N mark children a

theorem count_eq_eval {α : Type*} [DecidableEq α] [Fintype α] {n : ℕ} (N : Network α n) (i : Fin n) (a : α) :
    pathCount N i a = eval N (fun b => if b = a then 1 else 0) i := by
  exact MuFingerprint.count_eq_eval N i a

theorem eval_eq_linearHash {α : Type*} [DecidableEq α] [Fintype α] {n : ℕ}
    (N : Network α n) (w : α → ℤ) (i : Fin n) :
    eval N w i = linearHash (pathCount N i) w := by
  exact MuFingerprint.eval_eq_linearHash N w i

theorem mass_eq_total_paths {α : Type*} [DecidableEq α] [Fintype α] {n : ℕ}
    (N : Network α n) (i : Fin n) :
    eval N (fun _ => (1 : ℕ)) i = ∑ a, pathCount N i a := by
  exact MuFingerprint.mass_eq_total_paths N i

theorem mass_bound {α : Type*} [DecidableEq α] [Fintype α] {n : ℕ} (N : Network α n) (i : Fin n) :
    eval N (fun _ => (1 : ℕ)) i ≤ 2 ^ i.val := by
  exact MuFingerprint.mass_bound N i

theorem scalar_bound_by_mass {α : Type*} [DecidableEq α] [Fintype α] {n Q : ℕ} (N : Network α n) (w : Sample α Q)
    (i : Fin n) :
    eval N (fun a => (w a).val) i ≤ (Q - 1) * eval N (fun _ => (1 : ℕ)) i := by
  exact MuFingerprint.scalar_bound_by_mass N w i

theorem scalar_bound {α : Type*} [DecidableEq α] [Fintype α] {n Q : ℕ} (N : Network α n) (w : Sample α Q)
    (i : Fin n) : eval N (fun a => (w a).val) i ≤ (Q - 1) * 2 ^ i.val := by
  exact MuFingerprint.scalar_bound N w i

theorem additionTrace_length {α : Type*} [DecidableEq α] [Fintype α] {n : ℕ} (N : Network α n) :
    (additionTrace N).length = edgeCount N := by
  exact MuFingerprint.additionTrace_length N

theorem scalar_collision_count {α : Type*} [DecidableEq α] [Fintype α] {Q : ℕ} (v u : Vector α) (hne : v ≠ u) :
    (scalarCollisions Q v u).card * Q ≤ Q ^ Fintype.card α := by
  exact MuFingerprint.scalar_collision_count v u hne

theorem pair_collision_count {α : Type*} [DecidableEq α] [Fintype α] (Q t : ℕ) (v u : Vector α) :
    (pairCollisions Q t v u).card * Q ^ t ≤ (Q ^ Fintype.card α) ^ t := by
  exact MuFingerprint.pair_collision_count Q t v u

theorem bad_sample_count {α : Type*} [DecidableEq α] [Fintype α] {M : ℕ} (Q t : ℕ) (v : Fin M → Vector α) :
    (badSamples Q t v).card * Q ^ t ≤ M.choose 2 * (Q ^ Fintype.card α) ^ t := by
  exact MuFingerprint.bad_sample_count Q t v

theorem distance_eq_symmetric_difference {β : Type*} [DecidableEq β] (s t : Multiset β) :
    distance s t = (s - t).card + (t - s).card := by
  exact MuFingerprint.distance_eq_symmetric_difference s t

theorem distance_map_le {β : Type*} {γ : Type*} [DecidableEq β] [DecidableEq γ] (s t : Multiset β) (f : β → γ) :
    distance (s.map f) (t.map f) ≤ distance s t := by
  exact MuFingerprint.distance_map_le s t f

theorem distance_map_eq_of_injOn {β : Type*} {γ : Type*} [DecidableEq β] [DecidableEq γ] (s t : Multiset β) (f : β → γ)
    (hf : Set.InjOn f {x | x ∈ s ∨ x ∈ t}) :
    distance (s.map f) (t.map f) = distance s t := by
  exact MuFingerprint.distance_map_eq_of_injOn s t f hf

theorem distance_refinement {β : Type*} {γ : Type*} {η : Type*} [DecidableEq β] [DecidableEq γ] [DecidableEq η] (s t : Multiset β) (h : β → γ) (p : γ → η) :
    distance (s.map (p ∘ h)) (t.map (p ∘ h)) ≤ distance (s.map h) (t.map h) := by
  exact MuFingerprint.distance_refinement s t h p

theorem estimate_le_true {α : Type*} [DecidableEq α] [Fintype α] {m n Q t : ℕ} (N : Network α m) (N' : Network α n)
    (W : Fin t → Sample α Q) : estimatedDistance N N' W ≤ muDistance N N' := by
  exact MuFingerprint.estimate_le_true N N' W

theorem estimate_refines {α : Type*} [DecidableEq α] [Fintype α] {m n Q s t : ℕ} (N : Network α m) (N' : Network α n)
    (W : Fin t → Sample α Q) (ρ : Fin s → Fin t) :
    estimatedDistance N N' (fun j => W (ρ j)) ≤ estimatedDistance N N' W := by
  exact MuFingerprint.estimate_refines N N' W ρ

theorem computedSketches_eq {α : Type*} [DecidableEq α] [Fintype α] {n Q t : ℕ} (N : Network α n)
    (W : Fin t → Sample α Q) :
    computedSketches N W = (vectors N).map (fun v => fingerprint v W) := by
  exact MuFingerprint.computedSketches_eq N W

theorem computed_le_true {α : Type*} [DecidableEq α] [Fintype α] {m n Q t : ℕ} (N : Network α m) (N' : Network α n)
    (W : Fin t → Sample α Q) : computedDistance N N' W ≤ muDistance N N' := by
  exact MuFingerprint.computed_le_true N N' W

theorem exact_of_not_bad {α : Type*} [DecidableEq α] [Fintype α] {m n Q t : ℕ} (N : Network α m) (N' : Network α n)
    (W : Fin t → Sample α Q) (hW : W ∉ badSamples Q t (jointFamily N N')) :
    computedDistance N N' W = muDistance N N' := by
  exact MuFingerprint.exact_of_not_bad N N' W hW

theorem network_failure_count {α : Type*} [DecidableEq α] [Fintype α] {m n : ℕ} (N : Network α m) (N' : Network α n)
    (Q t : ℕ) :
    (failureSamples N N' Q t).card * Q ^ t ≤
      (m + n).choose 2 * (Q ^ Fintype.card α) ^ t := by
  exact MuFingerprint.network_failure_count N N' Q t

theorem network_failure_probability {α : Type*} [DecidableEq α] [Fintype α] {m n : ℕ} (N : Network α m) (N' : Network α n)
    (Q t : ℕ) (hQ : 0 < Q) :
    ((failureSamples N N' Q t).card : ℚ) /
        ((Q ^ Fintype.card α) ^ t : ℕ) ≤
      ((m + n).choose 2 : ℚ) / (Q ^ t : ℕ) := by
  exact MuFingerprint.network_failure_probability N N' Q t hQ

theorem computed_refines {α : Type*} [DecidableEq α] [Fintype α] {m n Q s t : ℕ} (N : Network α m) (N' : Network α n)
    (W : Fin t → Sample α Q) (ρ : Fin s → Fin t) :
    computedDistance N N' (fun j => W (ρ j)) ≤ computedDistance N N' W := by
  exact MuFingerprint.computed_refines N N' W ρ

theorem modular_eval_eq {α : Type*} [DecidableEq α] [Fintype α] {n p : ℕ} (N : Network α n) (w : α → Fin p) (i : Fin n) :
    eval N (fun a => ((w a).val : ZMod p)) i = modularHash p (pathCount N i) w := by
  exact MuFingerprint.modular_eval_eq N w i

theorem pathCount_le_power {α : Type*} [DecidableEq α] [Fintype α] {n M : ℕ} (N : Network α n) (hn : n ≤ M)
    (i : Fin n) (a : α) : pathCount N i a ≤ 2 ^ M := by
  exact MuFingerprint.pathCount_le_power N hn i a

theorem prime_divisor_count {D M : ℕ} (hD : 0 < D) (hbound : D ≤ 2 ^ M) :
    D.primeFactors.card ≤ M := by
  exact MuFingerprint.prime_divisor_count hD hbound

theorem fixed_prime_collision_count {α : Type*} [DecidableEq α] [Fintype α] (P : PrimePool) (q : PrimeIndex P)
    (v u : Vector α) (a : α) (ha : (v a : ZMod q.val) - (u a : ZMod q.val) ≠ 0) :
    (fixedPrimeCollisions P q v u).card * q.val ≤ Fintype.card (PoolWeights α P) := by
  exact MuFingerprint.fixed_prime_collision_count P q v u a ha

theorem prime_scalar_collision_count {α : Type*} [DecidableEq α] [Fintype α] (P : PrimePool) {M : ℕ}
    (hsize : 4 * M ≤ P.primes.card) (v u : Vector α) (hne : v ≠ u)
    (hv : ∀ a, v a ≤ 2 ^ M) (hu : ∀ a, u a ≤ 2 ^ M) :
    (primeScalarCollisions P v u).card * 2 ≤ Fintype.card (PrimeSample α P) := by
  exact MuFingerprint.prime_scalar_collision_count P hsize v u hne hv hu

theorem modular_computed_eq {α : Type*} [DecidableEq α] [Fintype α] (P : PrimePool) {n t : ℕ} (N : Network α n)
    (W : Fin t → PrimeSample α P) :
    modularComputedSketches P N W = (vectors N).map (fun v => primeFingerprint P v W) := by
  exact MuFingerprint.modular_computed_eq P N W

theorem modular_computed_le {α : Type*} [DecidableEq α] [Fintype α] (P : PrimePool) {m n t : ℕ} (N : Network α m) (N' : Network α n)
    (W : Fin t → PrimeSample α P) : modularComputedDistance P N N' W ≤ muDistance N N' := by
  exact MuFingerprint.modular_computed_le P N N' W

theorem modular_exact_of_not_bad {α : Type*} [DecidableEq α] [Fintype α] (P : PrimePool) {m n t : ℕ} (N : Network α m) (N' : Network α n)
    (W : Fin t → PrimeSample α P) (hW : W ∉ primeBadSamples P t (jointFamily N N')) :
    modularComputedDistance P N N' W = muDistance N N' := by
  exact MuFingerprint.modular_exact_of_not_bad P N N' W hW

theorem modular_network_failure_count {α : Type*} [DecidableEq α] [Fintype α] (P : PrimePool) {m n : ℕ}
    (N : Network α m) (N' : Network α n) (hsize : 4 * (m + n) ≤ P.primes.card) (t : ℕ) :
    (modularFailureSamples P N N' t).card * 2 ^ t ≤
      (m + n).choose 2 * Fintype.card (PrimeSample α P) ^ t := by
  exact MuFingerprint.modular_network_failure_count P N N' hsize t

theorem modular_network_failure_probability {α : Type*} [DecidableEq α] [Fintype α] (P : PrimePool) {m n : ℕ}
    (N : Network α m) (N' : Network α n) (hsize : 4 * (m + n) ≤ P.primes.card)
    (hP : 0 < P.primes.card) (t : ℕ) :
    ((modularFailureSamples P N N' t).card : ℚ) /
      (Fintype.card (PrimeSample α P) ^ t : ℕ) ≤ ((m + n).choose 2 : ℚ) / (2 ^ t : ℕ) := by
  exact MuFingerprint.modular_network_failure_probability P N N' hsize hP t

theorem modular_computed_refines {α : Type*} [DecidableEq α] [Fintype α] (P : PrimePool) {m n s t : ℕ}
    (N : Network α m) (N' : Network α n) (W : Fin t → PrimeSample α P) (ρ : Fin s → Fin t) :
    modularComputedDistance P N N' (fun j => W (ρ j)) ≤ modularComputedDistance P N N' W := by
  exact MuFingerprint.modular_computed_refines P N N' W ρ

theorem modular_scalar_bound {α : Type*} [DecidableEq α] [Fintype α] (P : PrimePool) {n : ℕ} (N : Network α n)
    (s : PrimeSample α P) (i : Fin n) :
    (eval N (fun a => ((s.2 s.1 a).val : ZMod s.1.val)) i).val < s.1.val := by
  exact MuFingerprint.modular_scalar_bound P N s i

theorem prime_supply_quadratic (M : ℕ) :
    4 * (M + 1) ≤ Nat.primeCounting (256 * (M + 1) ^ 2) := by
  exact MuFingerprint.prime_supply_quadratic M

theorem exists_small_prime_pool (M : ℕ) :
    ∃ P : PrimePool, P.primes.card = 4 * M + 3 ∧
      ∀ p ∈ P.primes, p ≤ 256 * (M + 1) ^ 2 := by
  exact MuFingerprint.exists_small_prime_pool M

theorem prime_supply_quasilinear (M k : ℕ) (hk : 1 ≤ k)
    (hM : M + 1 ≤ 2 ^ k) (hkPow : k ≤ 2 ^ k) :
    8 * (M + 1) ≤ Nat.primeCounting (64 * (M + 1) * k) := by
  exact MuFingerprint.prime_supply_quasilinear M k hk hM hkPow

theorem prime_supply_bitlength (M : ℕ) :
    8 * (M + 1) ≤ Nat.primeCounting (64 * (M + 1) * Nat.size (M + 1)) := by
  exact MuFingerprint.prime_supply_bitlength M

theorem exists_fast_prime_pool (M : ℕ) :
    ∃ P : PrimePool, P.primes.card = 4 * M + 3 ∧
      ∀ p ∈ P.primes, p ≤ 64 * (M + 1) * Nat.size (M + 1) := by
  exact MuFingerprint.exists_fast_prime_pool M

theorem vertex_step {X : Type*} {n : ℕ} (N : Network X n) (x z : Fin n) :
    nodeCount N x z = (if x = z then 1 else 0) + ∑ y ∈ succs N x, nodeCount N y z := by
  exact MuFingerprint.vertex_step N x z

theorem marked_at {X : Type*} [DecidableEq X] {n : ℕ} (N : Network X n)
    (x z : Fin n) (i : X) (mark : ∀ v, markAt N v = some i ↔ v = z) :
    pathCount N x i = nodeCount N x z := by
  exact MuFingerprint.marked_at N x z i mark

theorem unique_parent {X : Type*} {n : ℕ} (N : Network X n) (r z : Fin n)
    (only : ∀ v, z ∈ succs N v ↔ v = r) (x : Fin n) :
    nodeCount N x z = nodeCount N x r + if x = z then 1 else 0 := by
  exact MuFingerprint.unique_parent N r z only x

open scoped Classical in
theorem tail_counts {V : Type*} (paths : V → V → ℕ) (x r : V) (l : List V) (y : V)
    (chain : TailChain paths r l y) (distinct : l.Nodup) :
    paths x y = paths x r + if x ∈ l then 1 else 0 := by
  exact MuFingerprint.tail_counts paths x r l y chain distinct

theorem forest_profile {X G V : Type*} (L : Layout X G)
    (paths : V → V → ℕ) (root : G → V) (leaf : X → V) (tail : X → List V)
    (chain : ∀ i, TailChain paths (root (L.group i)) (tail i) (leaf i))
    (distinct : ∀ i, (tail i).Nodup) (x : V)
    (interval : ∀ g, ∃ a b : ℤ, ∀ i, L.group i = g →
      (x ∈ tail i ↔ a ≤ L.pos i ∧ L.pos i ≤ b)) :
    Profiled L (fun i => paths x (leaf i)) := by
  exact MuFingerprint.forest_profile L paths root leaf tail chain distinct x interval

theorem row_form {X G : Type*} [DecidableEq X] (L : Layout X G) {n : ℕ}
    (N : Network X n) (A : Forest N L) (x : Fin n) : Profiled L (pathCount N x) := by
  exact MuFingerprint.row_form L N A x

theorem interval_moments {X : Type*} (A : Finset X) (v w : Vector X) (p : X → ℤ)
    (m a b : ℤ) (interval : ∀ i ∈ A,
      (v i : ℤ) = m + if a ≤ p i ∧ p i ≤ b then 1 else 0)
    (mass : ∑ x ∈ A, (v x : ℤ) = ∑ x ∈ A, (w x : ℤ))
    (first : ∑ x ∈ A, (v x : ℤ) * p x = ∑ x ∈ A, (w x : ℤ) * p x)
    (second : ∑ x ∈ A, (v x : ℤ) * (p x)^2 = ∑ x ∈ A, (w x : ℤ) * (p x)^2) :
    (∑ x ∈ A, (v x : ℤ)^2) ≤ ∑ x ∈ A, (w x : ℤ)^2 ∧
    ((∑ x ∈ A, (v x : ℤ)^2) = ∑ x ∈ A, (w x : ℤ)^2 → ∀ i ∈ A, v i = w i) := by
  exact MuFingerprint.interval_moments A v w p m a b interval mass first second

theorem across_layout {X G : Type*} [Fintype X] [Fintype G] [DecidableEq G]
    (L : Layout X G) (v w : Vector X) (hv : Profiled L v)
    (he : moment L v = moment L w) :
    energy v ≤ energy w ∧ (energy v = energy w → v = w) := by
  exact MuFingerprint.across_layout L v w hv he

theorem pair_of_layouts {X G H : Type*} [Fintype X] [Fintype G] [Fintype H]
    [DecidableEq G] [DecidableEq H] (L : Layout X G) (R : Layout X H) (v w : Vector X)
    (hv : Profiled L v ∨ Profiled R v) (hw : Profiled L w ∨ Profiled R w)
    (e : (moment L v, moment R v) = (moment L w, moment R w)) :
    v = w := by
  exact MuFingerprint.pair_of_layouts L R v w hv hw e

theorem sweep_moment {X G : Type*} [Fintype X] [DecidableEq X] [DecidableEq G]
    (L : Layout X G) {n : ℕ} (N : Network X n) (i : Fin n) :
    sweep L N i = moment L (pathCount N i) := by
  exact MuFingerprint.sweep_moment L N i

theorem exact_distance {X G H : Type*} [Fintype X] [DecidableEq X] [Fintype G]
    [DecidableEq G] [Fintype H] [DecidableEq H] (L : Layout X G) (R : Layout X H)
    {m n : ℕ} (N : Network X m) (N' : Network X n)
    (left : ∀ i, Profiled L (pathCount N i)) (right : ∀ j, Profiled R (pathCount N' j)) :
    distance (signatures L R N) (signatures L R N') = muDistance N N' := by
  exact MuFingerprint.exact_distance L R N N' left right

theorem forest_distance {X G H : Type*} [Fintype X] [DecidableEq X] [Fintype G]
    [DecidableEq G] [Fintype H] [DecidableEq H] (L : Layout X G) (R : Layout X H)
    {m n : ℕ} (N : Network X m) (N' : Network X n)
    (A : Forest N L) (B : Forest N' R) :
    distance (signatures L R N) (signatures L R N') = muDistance N N' := by
  exact MuFingerprint.forest_distance L R N N' A B

theorem through_recurrence {V : Type*} (F : Flow V) (x y : V) (ny : y ≠ F.root) :
    Through F x y ↔ x = y ∨ ∀ w, F.arc w y → Through F x w := by
  exact MuFingerprint.through_recurrence F x y ny

theorem through_reaches {V : Type*} (F : Flow V) (x y : V) (h : Through F x y) :
    ReflTransGen F.arc x y := by
  exact MuFingerprint.through_reaches F x y h

theorem through_order {V : Type*} (F : Flow V) (x y z : V)
    (hx : Through F x z) (hy : Through F y z) (le : F.rank x ≤ F.rank y) :
    Through F x y := by
  exact MuFingerprint.through_order F x y z hx hy le

theorem parent_exists {V : Type*} [Fintype V] (F : Flow V) : ∃ d, DomParent F d := by
  exact MuFingerprint.parent_exists F

theorem dominator_tree {V : Type*} (F : Flow V) (d : V → V) (hd : DomParent F d)
    (x y : V) :
    Through F x y ↔ ReflTransGen (DomLink F d) x y := by
  exact MuFingerprint.dominator_tree F d hd x y

theorem mask_pass {V X : Type*} [Fintype V] (E : V → V → Prop) (rank : V → ℕ)
    (he : ∀ x y, E x y → rank x < rank y) (leaf : X → V) (m : V → X → Prop)
    (hm : MaskPass E leaf m) (v : V) (i : X) :
    m v i ↔ ReflTransGen E v (leaf i) := by
  exact MuFingerprint.mask_pass E rank he leaf m hm v i

theorem pair_correct {V X : Type*} [Fintype V] (F : Flow V) (d : V → V)
    (hd : DomParent F d) (leaf : X → V) (r s : V → X → Prop)
    (hr : MaskPass F.arc leaf r) (hs : MaskPass (DomLink F d) leaf s) (v : V) :
    keyPair r s v = ((fun i => tripartition F leaf v i ≠ 2),
      (fun i => tripartition F leaf v i = 0)) := by
  exact MuFingerprint.pair_correct F d hd leaf r s hr hs v

theorem trip_distance {V W X : Type*} [Fintype V] [Fintype W]
    (F : Flow V) (G : Flow W) (d : V → V) (d' : W → W)
    (hd : DomParent F d) (hd' : DomParent G d') (l : X → V) (l' : X → W)
    (r s : V → X → Prop) (r' s' : W → X → Prop)
    (hr : MaskPass F.arc l r) (hs : MaskPass (DomLink F d) l s)
    (hr' : MaskPass G.arc l' r') (hs' : MaskPass (DomLink G d') l' s')
    (c : V → ℕ) (c' : W → ℕ) (ok : V → Prop) (ok' : W → Prop) :
    tripRate c c' ok ok' (keyPair r s) (keyPair r' s') =
    tripRate c c' ok ok' (tripartition F l) (tripartition G l') := by
  exact MuFingerprint.trip_distance F G d d' hd hd' l l' r s r' s' hr hs hr' hs' c c' ok ok'

theorem rank_exact {V I A : Type*} (key : V → I → A) (step : (V → ℕ) → (V → A) → V → ℕ)
    (h : Ranked key step) (order : List I) (cover : ∀ i, i ∈ order) (u v : V) :
    streamRank key step order (fun _ => 0) u = streamRank key step order (fun _ => 0) v ↔
    key u = key v := by
  exact MuFingerprint.rank_exact key step h order cover u v

end MuFingerprintChallenge
