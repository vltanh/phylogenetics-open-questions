module

public import MuFingerprint.Modular

/-! Exact restatements of the independent Challenge, proved by the
substantive path, collision and multiset development. Uncompiled draft. -/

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
  exact MuFingerprint.pathCount_new N mark children a

/-- Lemma 2.1; statement copied from MuFingerprint.Paths. -/
theorem count_eq_eval {n : ℕ} (N : Network α n) (i : Fin n) (a : α) :
    pathCount N i a = eval N (fun b => if b = a then 1 else 0) i := by
  exact MuFingerprint.count_eq_eval N i a

/-- Lemma 2.2; statement copied from MuFingerprint.Paths. -/
theorem eval_eq_linearHash [Fintype α] {n : ℕ}
    (N : Network α n) (w : α → ℤ) (i : Fin n) :
    eval N w i = linearHash (pathCount N i) w := by
  exact MuFingerprint.eval_eq_linearHash N w i

/-- Lemma 2.2; statement copied from MuFingerprint.Paths. -/
theorem mass_eq_total_paths [Fintype α] {n : ℕ}
    (N : Network α n) (i : Fin n) :
    eval N (fun _ => (1 : ℕ)) i = ∑ a, pathCount N i a := by
  exact MuFingerprint.mass_eq_total_paths N i

/-- Lemma 2.3; statement copied from MuFingerprint.Paths. -/
theorem mass_bound {n : ℕ} (N : Network α n) (i : Fin n) :
    eval N (fun _ => (1 : ℕ)) i ≤ 2 ^ i.val := by
  exact MuFingerprint.mass_bound N i

/-- Lemma 2.3; statement copied from MuFingerprint.Paths. -/
theorem scalar_bound_by_mass {n Q : ℕ} (N : Network α n) (w : Sample α Q)
    (i : Fin n) :
    eval N (fun a => (w a).val) i ≤ (Q - 1) * eval N (fun _ => (1 : ℕ)) i := by
  exact MuFingerprint.scalar_bound_by_mass N w i

/-- Lemma 2.3; statement copied from MuFingerprint.Paths. -/
theorem scalar_bound {n Q : ℕ} (N : Network α n) (w : Sample α Q)
    (i : Fin n) : eval N (fun a => (w a).val) i ≤ (Q - 1) * 2 ^ i.val := by
  exact MuFingerprint.scalar_bound N w i

/-- Lemma 2.4; statement copied from MuFingerprint.Paths. -/
theorem additionTrace_length {n : ℕ} (N : Network α n) :
    (additionTrace N).length = edgeCount N := by
  exact MuFingerprint.additionTrace_length N

/-- Lemma 3.1; statement copied from MuFingerprint.Collision. -/
theorem scalar_collision_count {Q : ℕ} (v u : Vector α) (hne : v ≠ u) :
    (scalarCollisions Q v u).card * Q ≤ Q ^ Fintype.card α := by
  exact MuFingerprint.scalar_collision_count v u hne

/-- Lemma 3.2; statement copied from MuFingerprint.Collision. -/
theorem pair_collision_count (Q t : ℕ) (v u : Vector α) :
    (pairCollisions Q t v u).card * Q ^ t ≤ (Q ^ Fintype.card α) ^ t := by
  exact MuFingerprint.pair_collision_count Q t v u

/-- Theorem 3.3; statement copied from MuFingerprint.Collision. -/
theorem bad_sample_count {M : ℕ} (Q t : ℕ) (v : Fin M → Vector α) :
    (badSamples Q t v).card * Q ^ t ≤ M.choose 2 * (Q ^ Fintype.card α) ^ t := by
  exact MuFingerprint.bad_sample_count Q t v

/-- Lemma 4.1; statement copied from MuFingerprint.Distance. -/
theorem distance_eq_symmetric_difference (s t : Multiset β) :
    distance s t = (s - t).card + (t - s).card := by
  exact MuFingerprint.distance_eq_symmetric_difference s t

/-- Lemma 4.1; statement copied from MuFingerprint.Distance. -/
theorem distance_map_le (s t : Multiset β) (f : β → γ) :
    distance (s.map f) (t.map f) ≤ distance s t := by
  exact MuFingerprint.distance_map_le s t f

/-- Lemma 4.2; statement copied from MuFingerprint.Distance. -/
theorem distance_map_eq_of_injOn (s t : Multiset β) (f : β → γ)
    (hf : Set.InjOn f {x | x ∈ s ∨ x ∈ t}) :
    distance (s.map f) (t.map f) = distance s t := by
  exact MuFingerprint.distance_map_eq_of_injOn s t f hf

/-- Lemma 4.3; statement copied from MuFingerprint.Distance. -/
theorem distance_refinement (s t : Multiset β) (h : β → γ) (p : γ → η) :
    distance (s.map (p ∘ h)) (t.map (p ∘ h)) ≤ distance (s.map h) (t.map h) := by
  exact MuFingerprint.distance_refinement s t h p

/-- Corollary 4.4; statement copied from MuFingerprint.Distance. -/
theorem estimate_le_true {m n Q t : ℕ} (N : Network α m) (N' : Network α n)
    (W : Fin t → Sample α Q) : estimatedDistance N N' W ≤ muDistance N N' := by
  exact MuFingerprint.estimate_le_true N N' W

/-- Corollary 4.4; statement copied from MuFingerprint.Distance. -/
theorem estimate_refines {m n Q s t : ℕ} (N : Network α m) (N' : Network α n)
    (W : Fin t → Sample α Q) (ρ : Fin s → Fin t) :
    estimatedDistance N N' (fun j => W (ρ j)) ≤ estimatedDistance N N' W := by
  exact MuFingerprint.estimate_refines N N' W ρ

/-- Theorem 5.1(a); statement copied from MuFingerprint.Main. -/
theorem computedSketches_eq {n Q t : ℕ} (N : Network α n)
    (W : Fin t → Sample α Q) :
    computedSketches N W = (vectors N).map (fun v => fingerprint v W) := by
  exact MuFingerprint.computedSketches_eq N W

/-- Theorem 5.1(b); statement copied from MuFingerprint.Main. -/
theorem computed_le_true {m n Q t : ℕ} (N : Network α m) (N' : Network α n)
    (W : Fin t → Sample α Q) : computedDistance N N' W ≤ muDistance N N' := by
  exact MuFingerprint.computed_le_true N N' W

/-- Theorem 5.1(c); statement copied from MuFingerprint.Main. -/
theorem exact_of_not_bad {m n Q t : ℕ} (N : Network α m) (N' : Network α n)
    (W : Fin t → Sample α Q) (hW : W ∉ badSamples Q t (jointFamily N N')) :
    computedDistance N N' W = muDistance N N' := by
  exact MuFingerprint.exact_of_not_bad N N' W hW

/-- Theorem 5.1(d); statement copied from MuFingerprint.Main. -/
theorem network_failure_count {m n : ℕ} (N : Network α m) (N' : Network α n)
    (Q t : ℕ) :
    (failureSamples N N' Q t).card * Q ^ t ≤
      (m + n).choose 2 * (Q ^ Fintype.card α) ^ t := by
  exact MuFingerprint.network_failure_count N N' Q t

/-- Theorem 5.1(d); statement copied from MuFingerprint.Main. -/
theorem network_failure_probability {m n : ℕ} (N : Network α m) (N' : Network α n)
    (Q t : ℕ) (hQ : 0 < Q) :
    ((failureSamples N N' Q t).card : ℚ) /
        ((Q ^ Fintype.card α) ^ t : ℕ) ≤
      ((m + n).choose 2 : ℚ) / (Q ^ t : ℕ) := by
  exact MuFingerprint.network_failure_probability N N' Q t hQ

/-- Theorem 5.1(e); statement copied from MuFingerprint.Main. -/
theorem computed_refines {m n Q s t : ℕ} (N : Network α m) (N' : Network α n)
    (W : Fin t → Sample α Q) (ρ : Fin s → Fin t) :
    computedDistance N N' (fun j => W (ρ j)) ≤ computedDistance N N' W := by
  exact MuFingerprint.computed_refines N N' W ρ

/-- Lemma 6.1; statement copied from MuFingerprint.Modular. -/
theorem modular_eval_eq {n p : ℕ} (N : Network α n) (w : α → Fin p) (i : Fin n) :
    eval N (fun a => ((w a).val : ZMod p)) i = modularHash p (pathCount N i) w := by
  exact MuFingerprint.modular_eval_eq N w i

/-- Lemma 6.1; statement copied from MuFingerprint.Modular. -/
theorem pathCount_le_power {n M : ℕ} (N : Network α n) (hn : n ≤ M)
    (i : Fin n) (a : α) : pathCount N i a ≤ 2 ^ M := by
  exact MuFingerprint.pathCount_le_power N hn i a

/-- Lemma 6.2; statement copied from MuFingerprint.Modular. -/
theorem prime_divisor_count {D M : ℕ} (hD : 0 < D) (hbound : D ≤ 2 ^ M) :
    D.primeFactors.card ≤ M := by
  exact MuFingerprint.prime_divisor_count hD hbound

/-- Lemma 6.3; statement copied from MuFingerprint.Modular. -/
theorem fixed_prime_collision_count (P : PrimePool) (q : PrimeIndex P)
    (v u : Vector α) (a : α) (ha : (v a : ZMod q.val) - (u a : ZMod q.val) ≠ 0) :
    (fixedPrimeCollisions P q v u).card * q.val ≤ Fintype.card (PoolWeights α P) := by
  exact MuFingerprint.fixed_prime_collision_count P q v u a ha

/-- Lemma 6.4; statement copied from MuFingerprint.Modular. -/
theorem prime_scalar_collision_count (P : PrimePool) {M : ℕ}
    (hsize : 4 * M ≤ P.primes.card) (v u : Vector α) (hne : v ≠ u)
    (hv : ∀ a, v a ≤ 2 ^ M) (hu : ∀ a, u a ≤ 2 ^ M) :
    (primeScalarCollisions P v u).card * 2 ≤ Fintype.card (PrimeSample α P) := by
  exact MuFingerprint.prime_scalar_collision_count P hsize v u hne hv hu

/-- Theorem 6.5(a); statement copied from MuFingerprint.Modular. -/
theorem modular_computed_eq (P : PrimePool) {n t : ℕ} (N : Network α n)
    (W : Fin t → PrimeSample α P) :
    modularComputedSketches P N W = (vectors N).map (fun v => primeFingerprint P v W) := by
  exact MuFingerprint.modular_computed_eq P N W

/-- Theorem 6.5(b); statement copied from MuFingerprint.Modular. -/
theorem modular_computed_le (P : PrimePool) {m n t : ℕ} (N : Network α m) (N' : Network α n)
    (W : Fin t → PrimeSample α P) : modularComputedDistance P N N' W ≤ muDistance N N' := by
  exact MuFingerprint.modular_computed_le P N N' W

/-- Theorem 6.5(c); statement copied from MuFingerprint.Modular. -/
theorem modular_exact_of_not_bad (P : PrimePool) {m n t : ℕ} (N : Network α m) (N' : Network α n)
    (W : Fin t → PrimeSample α P) (hW : W ∉ primeBadSamples P t (jointFamily N N')) :
    modularComputedDistance P N N' W = muDistance N N' := by
  exact MuFingerprint.modular_exact_of_not_bad P N N' W hW

/-- Theorem 6.5(d); statement copied from MuFingerprint.Modular. -/
theorem modular_network_failure_count (P : PrimePool) {m n : ℕ}
    (N : Network α m) (N' : Network α n) (hsize : 4 * (m + n) ≤ P.primes.card) (t : ℕ) :
    (modularFailureSamples P N N' t).card * 2 ^ t ≤
      (m + n).choose 2 * Fintype.card (PrimeSample α P) ^ t := by
  exact MuFingerprint.modular_network_failure_count P N N' hsize t

/-- Theorem 6.5(d); statement copied from MuFingerprint.Modular. -/
theorem modular_network_failure_probability (P : PrimePool) {m n : ℕ}
    (N : Network α m) (N' : Network α n) (hsize : 4 * (m + n) ≤ P.primes.card)
    (hP : 0 < P.primes.card) (t : ℕ) :
    ((modularFailureSamples P N N' t).card : ℚ) /
      (Fintype.card (PrimeSample α P) ^ t : ℕ) ≤ ((m + n).choose 2 : ℚ) / (2 ^ t : ℕ) := by
  exact MuFingerprint.modular_network_failure_probability P N N' hsize hP t

/-- Theorem 6.5(e); statement copied from MuFingerprint.Modular. -/
theorem modular_computed_refines (P : PrimePool) {m n s t : ℕ}
    (N : Network α m) (N' : Network α n) (W : Fin t → PrimeSample α P) (ρ : Fin s → Fin t) :
    modularComputedDistance P N N' (fun j => W (ρ j)) ≤ modularComputedDistance P N N' W := by
  exact MuFingerprint.modular_computed_refines P N N' W ρ

/-- Lemma 6.6; statement copied from MuFingerprint.Modular. -/
theorem modular_scalar_bound (P : PrimePool) {n : ℕ} (N : Network α n)
    (s : PrimeSample α P) (i : Fin n) :
    (eval N (fun a => ((s.2 s.1 a).val : ZMod s.1.val)) i).val < s.1.val := by
  exact MuFingerprint.modular_scalar_bound P N s i

/-- Corollary 6.7; statement copied from MuFingerprint.PrimeSupply. -/
theorem prime_supply_quadratic (M : ℕ) :
    4 * (M + 1) ≤ Nat.primeCounting (256 * (M + 1) ^ 2) := by
  exact MuFingerprint.prime_supply_quadratic M

/-- Corollary 6.7; statement copied from MuFingerprint.PrimeSupply. -/
theorem exists_small_prime_pool (M : ℕ) :
    ∃ P : PrimePool, P.primes.card = 4 * M + 3 ∧
      ∀ p ∈ P.primes, p ≤ 256 * (M + 1) ^ 2 := by
  exact MuFingerprint.exists_small_prime_pool M

/-- Corollary 6.8; statement copied from MuFingerprint.PrimeSupply. -/
theorem prime_supply_quasilinear (M k : ℕ) (hk : 1 ≤ k)
    (hM : M + 1 ≤ 2 ^ k) (hkPow : k ≤ 2 ^ k) :
    8 * (M + 1) ≤ Nat.primeCounting (64 * (M + 1) * k) := by
  exact MuFingerprint.prime_supply_quasilinear M k hk hM hkPow

/-- Corollary 6.8; statement copied from MuFingerprint.PrimeSupply. -/
theorem prime_supply_bitlength (M : ℕ) :
    8 * (M + 1) ≤ Nat.primeCounting (64 * (M + 1) * Nat.size (M + 1)) := by
  exact MuFingerprint.prime_supply_bitlength M

/-- Corollary 6.8; statement copied from MuFingerprint.PrimeSupply. -/
theorem exists_fast_prime_pool (M : ℕ) :
    ∃ P : PrimePool, P.primes.card = 4 * M + 3 ∧
      ∀ p ∈ P.primes, p ≤ 64 * (M + 1) * Nat.size (M + 1) := by
  exact MuFingerprint.exists_fast_prime_pool M

end MuFingerprintChallenge
