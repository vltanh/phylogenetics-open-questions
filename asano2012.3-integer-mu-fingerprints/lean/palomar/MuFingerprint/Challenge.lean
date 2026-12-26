module

public import Mathlib

/-! Independent statement-only challenge; deliberate proof holes below.
Definitions are byte-synchronized with the substantive library.
This module must not import MuFingerprint.Main or the Solution. -/

@[expose] public section

-- BEGIN SHARED DEFINITIONS
namespace MuFingerprint

open scoped BigOperators

universe u

/-- A simple DAG, with edges from newer to older vertices and at most one mark
at a vertex. Repeated marks at different vertices are allowed. -/
inductive Network (α : Type u) : ℕ → Type u
  | empty : Network α 0
  | snoc {n : ℕ} (older : Network α n) (mark : Option α)
      (children : Finset (Fin n)) : Network α (n + 1)

variable {α : Type u}

/-- The concrete type of paths from a vertex to an occurrence of target a.
At a new vertex, a path either stops at its mark or chooses one actual outgoing
edge and continues in the older graph. These constructors distinguish paths,
even when several paths have the same terminal marked vertex. -/
def Path [DecidableEq α] : {n : ℕ} → (N : Network α n) → Fin n → α → Type
  | 0, .empty, i, _ => Fin.elim0 i
  | _ + 1, .snoc N mark children, i, a =>
      Fin.lastCases
        ((if mark = some a then Unit else Empty) ⊕
          (Σ c : {c // c ∈ children}, Path N c.1 a))
        (fun j => Path N j a) i

noncomputable instance pathFintype [DecidableEq α] {n : ℕ}
    (N : Network α n) (i : Fin n) (a : α) : Fintype (Path N i a) := by
  classical
  induction N generalizing i with
  | empty => exact Fin.elim0 i
  | @snoc n N mark children ih =>
      refine Fin.lastCases ?_ (fun j => ?_) i
      · change Fintype ((if mark = some a then Unit else Empty) ⊕
          (Σ c : {c // c ∈ children}, Path N c.1 a))
        letI : (c : {c // c ∈ children}) → Fintype (Path N c.1 a) :=
          fun c => ih c.1
        by_cases h : mark = some a <;> simp only [h, if_pos, if_neg] <;> infer_instance
      · simpa only [Path, Fin.lastCases_castSucc] using ih j

/-- Actual numbers of marked paths, defined independently of the scalar DP. -/
noncomputable def pathCount [DecidableEq α] {n : ℕ} (N : Network α n)
    (i : Fin n) (a : α) : ℕ := Fintype.card (Path N i a)

def seed {R : Type*} [Zero R] (mark : Option α) (weight : α → R) : R :=
  match mark with
  | none => 0
  | some a => weight a

/-- The scalar dynamic-programming recurrence. The implementation stores all
older values in an array, so each edge is read once per coordinate. -/
def eval {R : Type*} [AddCommMonoid R] : {n : ℕ} → Network α n →
    (α → R) → Fin n → R
  | 0, .empty, _, i => Fin.elim0 i
  | _ + 1, .snoc N mark children, w, i =>
      Fin.lastCases
        (seed mark w + ∑ c ∈ children, eval N w c)
        (eval N w) i

def edgeCount : {n : ℕ} → Network α n → ℕ
  | 0, .empty => 0
  | _ + 1, .snoc N _ children => edgeCount N + children.card

/-- One token per addition along a real graph edge. -/
def additionTrace : {n : ℕ} → Network α n → List (ℕ × ℕ)
  | 0, .empty => []
  | n + 1, .snoc N _ children =>
      additionTrace N ++ children.toList.map (fun c => (n, c.val))

abbrev Vector (α : Type*) := α → ℕ
abbrev Sample (α : Type*) (Q : ℕ) := α → Fin Q

def linearHash [Fintype α] (v : Vector α) (w : α → ℤ) : ℤ :=
  ∑ a, (v a : ℤ) * w a

def fingerprint [Fintype α] {Q t : ℕ} (v : Vector α)
    (W : Fin t → Sample α Q) : Fin t → ℤ :=
  fun j => linearHash v (fun a => ((W j a).val : ℤ))

noncomputable def vectors [DecidableEq α] {n : ℕ} (N : Network α n) :
    Multiset (Vector α) :=
  (Finset.univ : Finset (Fin n)).val.map (fun i => pathCount N i)

/-- Cardinality of the multiset symmetric difference, without a factor 1/2. -/
def distance {β : Type*} [DecidableEq β] (s t : Multiset β) : ℕ :=
  s.card + t.card - 2 * (s ∩ t).card

noncomputable def muDistance [DecidableEq α] [Fintype α] {m n : ℕ}
    (N : Network α m) (N' : Network α n) : ℕ :=
  distance (vectors N) (vectors N')

noncomputable def estimatedDistance [DecidableEq α] [Fintype α]
    {m n Q t : ℕ} (N : Network α m) (N' : Network α n)
    (W : Fin t → Sample α Q) : ℕ :=
  distance ((vectors N).map (fun v => fingerprint v W))
    ((vectors N').map (fun v => fingerprint v W))

/-- The actual output of the scalar graph recurrences: no path-count vector
occurs in this definition. -/
def computedSketches {n Q t : ℕ} (N : Network α n)
    (W : Fin t → Sample α Q) : Multiset (Fin t → ℤ) :=
  (Finset.univ : Finset (Fin n)).val.map
    (fun i j => eval N (fun a => ((W j a).val : ℤ)) i)

def computedDistance {m n Q t : ℕ} (N : Network α m) (N' : Network α n)
    (W : Fin t → Sample α Q) : ℕ :=
  distance (computedSketches N W) (computedSketches N' W)

noncomputable def scalarCollisions [DecidableEq α] [Fintype α]
    (Q : ℕ) (v u : Vector α) : Finset (Sample α Q) :=
  Finset.univ.filter (fun w =>
    linearHash v (fun a => ((w a).val : ℤ)) =
      linearHash u (fun a => ((w a).val : ℤ)))

noncomputable def pairCollisions [DecidableEq α] [Fintype α]
    (Q t : ℕ) (v u : Vector α) : Finset (Fin t → Sample α Q) :=
  if v = u then ∅ else Fintype.piFinset (fun _ => scalarCollisions Q v u)

def orderedPairs (M : ℕ) : Finset (Fin M × Fin M) :=
  Finset.univ.filter (fun p => p.1 < p.2)

noncomputable def badSamples [DecidableEq α] [Fintype α]
    {M : ℕ} (Q t : ℕ) (v : Fin M → Vector α) :
    Finset (Fin t → Sample α Q) :=
  (orderedPairs M).biUnion (fun p => pairCollisions Q t (v p.1) (v p.2))

noncomputable def jointFamily [DecidableEq α] {m n : ℕ}
    (N : Network α m) (N' : Network α n) : Fin (m + n) → Vector α :=
  Fin.addCases (fun i => pathCount N i) (fun i => pathCount N' i)

noncomputable def failureSamples [DecidableEq α] [Fintype α]
    {m n : ℕ} (N : Network α m) (N' : Network α n) (Q t : ℕ) :
    Finset (Fin t → Sample α Q) :=
  Finset.univ.filter (fun W => estimatedDistance N N' W ≠ muDistance N N')

/-- A finite pool of distinct odd primes. The pool is shared by both graphs. -/
structure PrimePool where
  primes : Finset ℕ
  prime : ∀ p ∈ primes, Nat.Prime p
  three_le : ∀ p ∈ primes, 3 ≤ p

abbrev PrimeIndex (P : PrimePool) := {p // p ∈ P.primes}
abbrev PoolWeights (α : Type*) (P : PrimePool) := (q : PrimeIndex P) → α → Fin q.val
/-- Equal-size fibers encode uniform prime choice, followed by uniform weights.
Only the chosen prime's component is read. Unused components are a coupling,
not work performed by the implementation. -/
abbrev PrimeSample (α : Type*) (P : PrimePool) := PrimeIndex P × PoolWeights α P

def modularHash [Fintype α] (p : ℕ) (v : Vector α) (w : α → Fin p) : ZMod p :=
  ∑ a, (v a : ZMod p) * (w a).val

def primeHash [Fintype α] (P : PrimePool) (v : Vector α) (s : PrimeSample α P) : ℕ :=
  (modularHash s.1.val v (s.2 s.1)).val

def primeFingerprint [Fintype α] (P : PrimePool) {t : ℕ} (v : Vector α)
    (W : Fin t → PrimeSample α P) : Fin t → ℕ := fun j => primeHash P v (W j)

def modularComputedSketches (P : PrimePool) {n t : ℕ} (N : Network α n)
    (W : Fin t → PrimeSample α P) : Multiset (Fin t → ℕ) :=
  (Finset.univ : Finset (Fin n)).val.map (fun i j =>
    (eval N (fun a => (((W j).2 (W j).1 a).val : ZMod (W j).1.val)) i).val)

def modularComputedDistance (P : PrimePool) {m n t : ℕ}
    (N : Network α m) (N' : Network α n) (W : Fin t → PrimeSample α P) : ℕ :=
  distance (modularComputedSketches P N W) (modularComputedSketches P N' W)

noncomputable def fixedPrimeCollisions [DecidableEq α] [Fintype α] (P : PrimePool)
    (q : PrimeIndex P) (v u : Vector α) : Finset (PoolWeights α P) :=
  Finset.univ.filter (fun w => modularHash q.val v (w q) = modularHash q.val u (w q))

noncomputable def primeScalarCollisions [DecidableEq α] [Fintype α] (P : PrimePool)
    (v u : Vector α) : Finset (PrimeSample α P) :=
  Finset.univ.filter (fun s => modularHash s.1.val v (s.2 s.1) = modularHash s.1.val u (s.2 s.1))

noncomputable def primePairCollisions [DecidableEq α] [Fintype α] (P : PrimePool)
    (t : ℕ) (v u : Vector α) : Finset (Fin t → PrimeSample α P) :=
  if v = u then ∅ else Fintype.piFinset (fun _ => primeScalarCollisions P v u)

noncomputable def primeBadSamples [DecidableEq α] [Fintype α] (P : PrimePool) {M : ℕ}
    (t : ℕ) (v : Fin M → Vector α) : Finset (Fin t → PrimeSample α P) :=
  (orderedPairs M).biUnion (fun p => primePairCollisions P t (v p.1) (v p.2))

noncomputable def modularFailureSamples [DecidableEq α] [Fintype α]
    (P : PrimePool) {m n : ℕ} (N : Network α m) (N' : Network α n) (t : ℕ) :
    Finset (Fin t → PrimeSample α P) :=
  Finset.univ.filter (fun W => modularComputedDistance P N N' W ≠ muDistance N N')

end MuFingerprint
-- END SHARED DEFINITIONS

@[expose] public section

namespace MuFingerprintChallenge

open scoped BigOperators
open MuFingerprint

variable {α β γ η : Type*} [DecidableEq α] [Fintype α]
  [DecidableEq β] [DecidableEq γ] [DecidableEq η]

/-- Lemma 2.1; statement copied from MuFingerprint.Paths. -/
theorem pathCount_new {n : ℕ} (N : Network α n)
    (mark : Option α) (children : Finset (Fin n)) (a : α) :
    pathCount (.snoc N mark children) (Fin.last n) a =
      (if mark = some a then 1 else 0) + ∑ c ∈ children, pathCount N c a := by
  sorry

/-- Lemma 2.1; statement copied from MuFingerprint.Paths. -/
theorem count_eq_eval {n : ℕ} (N : Network α n) (i : Fin n) (a : α) :
    pathCount N i a = eval N (fun b => if b = a then 1 else 0) i := by
  sorry

/-- Lemma 2.2; statement copied from MuFingerprint.Paths. -/
theorem eval_eq_linearHash [Fintype α] {n : ℕ}
    (N : Network α n) (w : α → ℤ) (i : Fin n) :
    eval N w i = linearHash (pathCount N i) w := by
  sorry

/-- Lemma 2.2; statement copied from MuFingerprint.Paths. -/
theorem mass_eq_total_paths [Fintype α] {n : ℕ}
    (N : Network α n) (i : Fin n) :
    eval N (fun _ => (1 : ℕ)) i = ∑ a, pathCount N i a := by
  sorry

/-- Lemma 2.3; statement copied from MuFingerprint.Paths. -/
theorem mass_bound {n : ℕ} (N : Network α n) (i : Fin n) :
    eval N (fun _ => (1 : ℕ)) i ≤ 2 ^ i.val := by
  sorry

/-- Lemma 2.3; statement copied from MuFingerprint.Paths. -/
theorem scalar_bound_by_mass {n Q : ℕ} (N : Network α n) (w : Sample α Q)
    (i : Fin n) :
    eval N (fun a => (w a).val) i ≤ (Q - 1) * eval N (fun _ => (1 : ℕ)) i := by
  sorry

/-- Lemma 2.3; statement copied from MuFingerprint.Paths. -/
theorem scalar_bound {n Q : ℕ} (N : Network α n) (w : Sample α Q)
    (i : Fin n) : eval N (fun a => (w a).val) i ≤ (Q - 1) * 2 ^ i.val := by
  sorry

/-- Lemma 2.4; statement copied from MuFingerprint.Paths. -/
theorem additionTrace_length {n : ℕ} (N : Network α n) :
    (additionTrace N).length = edgeCount N := by
  sorry

/-- Lemma 3.1; statement copied from MuFingerprint.Collision. -/
theorem scalar_collision_count {Q : ℕ} (v u : Vector α) (hne : v ≠ u) :
    (scalarCollisions Q v u).card * Q ≤ Q ^ Fintype.card α := by
  sorry

/-- Lemma 3.2; statement copied from MuFingerprint.Collision. -/
theorem pair_collision_count (Q t : ℕ) (v u : Vector α) :
    (pairCollisions Q t v u).card * Q ^ t ≤ (Q ^ Fintype.card α) ^ t := by
  sorry

/-- Theorem 3.3; statement copied from MuFingerprint.Collision. -/
theorem bad_sample_count {M : ℕ} (Q t : ℕ) (v : Fin M → Vector α) :
    (badSamples Q t v).card * Q ^ t ≤ M.choose 2 * (Q ^ Fintype.card α) ^ t := by
  sorry

/-- Lemma 4.1; statement copied from MuFingerprint.Distance. -/
theorem distance_eq_symmetric_difference (s t : Multiset β) :
    distance s t = (s - t).card + (t - s).card := by
  sorry

/-- Lemma 4.1; statement copied from MuFingerprint.Distance. -/
theorem distance_map_le (s t : Multiset β) (f : β → γ) :
    distance (s.map f) (t.map f) ≤ distance s t := by
  sorry

/-- Lemma 4.2; statement copied from MuFingerprint.Distance. -/
theorem distance_map_eq_of_injOn (s t : Multiset β) (f : β → γ)
    (hf : Set.InjOn f {x | x ∈ s ∨ x ∈ t}) :
    distance (s.map f) (t.map f) = distance s t := by
  sorry

/-- Lemma 4.3; statement copied from MuFingerprint.Distance. -/
theorem distance_refinement (s t : Multiset β) (h : β → γ) (p : γ → η) :
    distance (s.map (p ∘ h)) (t.map (p ∘ h)) ≤ distance (s.map h) (t.map h) := by
  sorry

/-- Corollary 4.4; statement copied from MuFingerprint.Distance. -/
theorem estimate_le_true {m n Q t : ℕ} (N : Network α m) (N' : Network α n)
    (W : Fin t → Sample α Q) : estimatedDistance N N' W ≤ muDistance N N' := by
  sorry

/-- Corollary 4.4; statement copied from MuFingerprint.Distance. -/
theorem estimate_refines {m n Q s t : ℕ} (N : Network α m) (N' : Network α n)
    (W : Fin t → Sample α Q) (ρ : Fin s → Fin t) :
    estimatedDistance N N' (fun j => W (ρ j)) ≤ estimatedDistance N N' W := by
  sorry

/-- Theorem 5.1(a); statement copied from MuFingerprint.Main. -/
theorem computedSketches_eq {n Q t : ℕ} (N : Network α n)
    (W : Fin t → Sample α Q) :
    computedSketches N W = (vectors N).map (fun v => fingerprint v W) := by
  sorry

/-- Theorem 5.1(b); statement copied from MuFingerprint.Main. -/
theorem computed_le_true {m n Q t : ℕ} (N : Network α m) (N' : Network α n)
    (W : Fin t → Sample α Q) : computedDistance N N' W ≤ muDistance N N' := by
  sorry

/-- Theorem 5.1(c); statement copied from MuFingerprint.Main. -/
theorem exact_of_not_bad {m n Q t : ℕ} (N : Network α m) (N' : Network α n)
    (W : Fin t → Sample α Q) (hW : W ∉ badSamples Q t (jointFamily N N')) :
    computedDistance N N' W = muDistance N N' := by
  sorry

/-- Theorem 5.1(d); statement copied from MuFingerprint.Main. -/
theorem network_failure_count {m n : ℕ} (N : Network α m) (N' : Network α n)
    (Q t : ℕ) :
    (failureSamples N N' Q t).card * Q ^ t ≤
      (m + n).choose 2 * (Q ^ Fintype.card α) ^ t := by
  sorry

/-- Theorem 5.1(d); statement copied from MuFingerprint.Main. -/
theorem network_failure_probability {m n : ℕ} (N : Network α m) (N' : Network α n)
    (Q t : ℕ) (hQ : 0 < Q) :
    ((failureSamples N N' Q t).card : ℚ) /
        ((Q ^ Fintype.card α) ^ t : ℕ) ≤
      ((m + n).choose 2 : ℚ) / (Q ^ t : ℕ) := by
  sorry

/-- Theorem 5.1(e); statement copied from MuFingerprint.Main. -/
theorem computed_refines {m n Q s t : ℕ} (N : Network α m) (N' : Network α n)
    (W : Fin t → Sample α Q) (ρ : Fin s → Fin t) :
    computedDistance N N' (fun j => W (ρ j)) ≤ computedDistance N N' W := by
  sorry

/-- Lemma 6.1; statement copied from MuFingerprint.Modular. -/
theorem modular_eval_eq {n p : ℕ} (N : Network α n) (w : α → Fin p) (i : Fin n) :
    eval N (fun a => ((w a).val : ZMod p)) i = modularHash p (pathCount N i) w := by
  sorry

/-- Lemma 6.1; statement copied from MuFingerprint.Modular. -/
theorem pathCount_le_power {n M : ℕ} (N : Network α n) (hn : n ≤ M)
    (i : Fin n) (a : α) : pathCount N i a ≤ 2 ^ M := by
  sorry

/-- Lemma 6.2; statement copied from MuFingerprint.Modular. -/
theorem prime_divisor_count {D M : ℕ} (hD : 0 < D) (hbound : D ≤ 2 ^ M) :
    D.primeFactors.card ≤ M := by
  sorry

/-- Lemma 6.3; statement copied from MuFingerprint.Modular. -/
theorem fixed_prime_collision_count (P : PrimePool) (q : PrimeIndex P)
    (v u : Vector α) (a : α) (ha : (v a : ZMod q.val) - (u a : ZMod q.val) ≠ 0) :
    (fixedPrimeCollisions P q v u).card * q.val ≤ Fintype.card (PoolWeights α P) := by
  sorry

/-- Lemma 6.4; statement copied from MuFingerprint.Modular. -/
theorem prime_scalar_collision_count (P : PrimePool) {M : ℕ}
    (hsize : 4 * M ≤ P.primes.card) (v u : Vector α) (hne : v ≠ u)
    (hv : ∀ a, v a ≤ 2 ^ M) (hu : ∀ a, u a ≤ 2 ^ M) :
    (primeScalarCollisions P v u).card * 2 ≤ Fintype.card (PrimeSample α P) := by
  sorry

/-- Theorem 6.5(a); statement copied from MuFingerprint.Modular. -/
theorem modular_computed_eq (P : PrimePool) {n t : ℕ} (N : Network α n)
    (W : Fin t → PrimeSample α P) :
    modularComputedSketches P N W = (vectors N).map (fun v => primeFingerprint P v W) := by
  sorry

/-- Theorem 6.5(b); statement copied from MuFingerprint.Modular. -/
theorem modular_computed_le (P : PrimePool) {m n t : ℕ} (N : Network α m) (N' : Network α n)
    (W : Fin t → PrimeSample α P) : modularComputedDistance P N N' W ≤ muDistance N N' := by
  sorry

/-- Theorem 6.5(c); statement copied from MuFingerprint.Modular. -/
theorem modular_exact_of_not_bad (P : PrimePool) {m n t : ℕ} (N : Network α m) (N' : Network α n)
    (W : Fin t → PrimeSample α P) (hW : W ∉ primeBadSamples P t (jointFamily N N')) :
    modularComputedDistance P N N' W = muDistance N N' := by
  sorry

/-- Theorem 6.5(d); statement copied from MuFingerprint.Modular. -/
theorem modular_network_failure_count (P : PrimePool) {m n : ℕ}
    (N : Network α m) (N' : Network α n) (hsize : 4 * (m + n) ≤ P.primes.card) (t : ℕ) :
    (modularFailureSamples P N N' t).card * 2 ^ t ≤
      (m + n).choose 2 * Fintype.card (PrimeSample α P) ^ t := by
  sorry

/-- Theorem 6.5(d); statement copied from MuFingerprint.Modular. -/
theorem modular_network_failure_probability (P : PrimePool) {m n : ℕ}
    (N : Network α m) (N' : Network α n) (hsize : 4 * (m + n) ≤ P.primes.card)
    (hP : 0 < P.primes.card) (t : ℕ) :
    ((modularFailureSamples P N N' t).card : ℚ) /
      (Fintype.card (PrimeSample α P) ^ t : ℕ) ≤ ((m + n).choose 2 : ℚ) / (2 ^ t : ℕ) := by
  sorry

/-- Theorem 6.5(e); statement copied from MuFingerprint.Modular. -/
theorem modular_computed_refines (P : PrimePool) {m n s t : ℕ}
    (N : Network α m) (N' : Network α n) (W : Fin t → PrimeSample α P) (ρ : Fin s → Fin t) :
    modularComputedDistance P N N' (fun j => W (ρ j)) ≤ modularComputedDistance P N N' W := by
  sorry

/-- Lemma 6.6; statement copied from MuFingerprint.Modular. -/
theorem modular_scalar_bound (P : PrimePool) {n : ℕ} (N : Network α n)
    (s : PrimeSample α P) (i : Fin n) :
    (eval N (fun a => ((s.2 s.1 a).val : ZMod s.1.val)) i).val < s.1.val := by
  sorry

/-- Corollary 6.7; statement copied from MuFingerprint.PrimeSupply. -/
theorem prime_supply_quadratic (M : ℕ) :
    4 * (M + 1) ≤ Nat.primeCounting (256 * (M + 1) ^ 2) := by
  sorry

/-- Corollary 6.7; statement copied from MuFingerprint.PrimeSupply. -/
theorem exists_small_prime_pool (M : ℕ) :
    ∃ P : PrimePool, P.primes.card = 4 * M + 3 ∧
      ∀ p ∈ P.primes, p ≤ 256 * (M + 1) ^ 2 := by
  sorry

/-- Corollary 6.8; statement copied from MuFingerprint.PrimeSupply. -/
theorem prime_supply_quasilinear (M k : ℕ) (hk : 1 ≤ k)
    (hM : M + 1 ≤ 2 ^ k) (hkPow : k ≤ 2 ^ k) :
    8 * (M + 1) ≤ Nat.primeCounting (64 * (M + 1) * k) := by
  sorry

/-- Corollary 6.8; statement copied from MuFingerprint.PrimeSupply. -/
theorem prime_supply_bitlength (M : ℕ) :
    8 * (M + 1) ≤ Nat.primeCounting (64 * (M + 1) * Nat.size (M + 1)) := by
  sorry

/-- Corollary 6.8; statement copied from MuFingerprint.PrimeSupply. -/
theorem exists_fast_prime_pool (M : ℕ) :
    ∃ P : PrimePool, P.primes.card = 4 * M + 3 ∧
      ∀ p ∈ P.primes, p ≤ 64 * (M + 1) * Nat.size (M + 1) := by
  sorry

end MuFingerprintChallenge
