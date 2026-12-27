module

public import MuFingerprint.Main
public import MuFingerprint.PrimeSupply

@[expose] public section

namespace MuFingerprint
open scoped BigOperators
variable {α : Type*} [DecidableEq α] [Fintype α]

/-- Lemma 6.1: the actual graph recurrence over a prime field hashes real paths. -/
theorem modular_eval_eq {n p : ℕ} (N : Network α n) (w : α → Fin p) (i : Fin n) :
    eval N (fun a => ((w a).val : ZMod p)) i = modularHash p (pathCount N i) w := by
  classical
  induction N with
  | empty => exact Fin.elim0 i
  | @snoc n N mark children ih =>
      refine Fin.lastCases ?_ (fun j => ?_) i
      · rw [eval_new]
        simp_rw [ih, modularHash, pathCount_new, Nat.cast_add, Nat.cast_sum,
          add_mul, Finset.sum_add_distrib, Finset.sum_mul]
        rw [Finset.sum_comm]
        congr 1
        cases mark <;> simp [seed]
      · simpa [modularHash] using ih j

/-- Lemma 6.1: every node coefficient has the claimed concrete exponential bound. -/
theorem pathCount_le_power {n M : ℕ} (N : Network α n) (hn : n ≤ M)
    (i : Fin n) (a : α) : pathCount N i a ≤ 2 ^ M := by
  calc
    _ ≤ ∑ b, pathCount N i b := Finset.single_le_sum (fun b _ => Nat.zero_le _) (Finset.mem_univ a)
    _ = eval N (fun _ => (1 : ℕ)) i := (mass_eq_total_paths N i).symm
    _ ≤ 2 ^ i.val := mass_bound N i
    _ ≤ 2 ^ M := Nat.pow_le_pow_right (by decide) (by omega)

/-- Lemma 6.2: a nonzero coefficient of magnitude at most 2^M has at most M
 distinct prime divisors. No prime distribution theorem is used here. -/
theorem prime_divisor_count {D M : ℕ} (hD : 0 < D) (hbound : D ≤ 2 ^ M) :
    D.primeFactors.card ≤ M := by
  have hpow : 2 ^ D.primeFactors.card ≤ ∏ p ∈ D.primeFactors, p := by
    calc
      _ = ∏ _p ∈ D.primeFactors, 2 := by simp
      _ ≤ _ := Finset.prod_le_prod (fun p hp => (Nat.prime_of_mem_primeFactors hp).two_le)
  have hprod : (∏ p ∈ D.primeFactors, p) ≤ D :=
    Nat.le_of_dvd hD (Nat.prod_primeFactors_dvd D)
  exact (pow_le_pow_iff_right₀ (by decide : 1 < (2 : ℕ))).mp (hpow.trans (hprod.trans hbound))

theorem bad_prime_index_count (P : PrimePool) {D M : ℕ}
    (hD : 0 < D) (hbound : D ≤ 2 ^ M) :
    ((Finset.univ : Finset (PrimeIndex P)).filter (fun q => q.val ∣ D)).card ≤ M := by
  classical
  let B := (Finset.univ : Finset (PrimeIndex P)).filter (fun q => q.val ∣ D)
  let f : {q // q ∈ B} → {p // p ∈ D.primeFactors} := fun q =>
    ⟨q.val.val, (P.prime _ q.val.property).mem_primeFactors
      (Finset.mem_filter.mp q.property).2 (Nat.ne_of_gt hD)⟩
  have hf : Function.Injective f := by
    intro x y h
    apply Subtype.ext
    apply Subtype.ext
    exact congrArg (fun p : {p // p ∈ D.primeFactors} => p.val) h
  have hc := Fintype.card_le_of_injective f hf
  have hb : B.card ≤ D.primeFactors.card := by simpa using hc
  exact hb.trans (prime_divisor_count hD hbound)

theorem modular_hash_update {p : ℕ} (v : Vector α) (w : α → Fin p)
    (a : α) (c : Fin p) :
    modularHash p v (Function.update w a c) = modularHash p v w +
      (v a : ZMod p) * ((c.val : ZMod p) - ((w a).val : ZMod p)) := by
  classical
  unfold modularHash
  calc
    _ = ∑ b, ((v b : ZMod p) * ((w b).val : ZMod p) +
        if b = a then (v a : ZMod p) * ((c.val : ZMod p) - ((w a).val : ZMod p)) else 0) := by
      apply Finset.sum_congr rfl
      intro b _
      by_cases h : b = a
      · subst b; simp only [Function.update_self, ite_true]; ring
      · simp [Function.update_apply, h, Ne.symm h]
    _ = _ := by rw [Finset.sum_add_distrib]; simp

/-- Lemma 6.3: an actual nonzero field coefficient bounds collisions in the
 equal-fiber sampling space, by updating one selected prime/target coordinate. -/
theorem fixed_prime_collision_count (P : PrimePool) (q : PrimeIndex P)
    (v u : Vector α) (a : α) (ha : (v a : ZMod q.val) - (u a : ZMod q.val) ≠ 0) :
    (fixedPrimeCollisions P q v u).card * q.val ≤ Fintype.card (PoolWeights α P) := by
  classical
  letI : Fact (Nat.Prime q.val) := ⟨P.prime _ q.property⟩
  let S := {w : PoolWeights α P // w ∈ fixedPrimeCollisions P q v u}
  let fill : S × Fin q.val → PoolWeights α P := fun r =>
    Function.update r.1.val q (Function.update (r.1.val q) a r.2)
  have hinj : Function.Injective fill := by
    rintro ⟨⟨w, hw⟩, c⟩ ⟨⟨z, hz⟩, d⟩ h
    have hcd : c = d := by simpa [fill] using congrFun (congrFun h q) a
    subst d
    have hw' : modularHash q.val v (w q) = modularHash q.val u (w q) :=
      (Finset.mem_filter.mp hw).2
    have hz' : modularHash q.val v (z q) = modularHash q.val u (z q) :=
      (Finset.mem_filter.mp hz).2
    have heq := congrArg (fun r : PoolWeights α P =>
      modularHash q.val v (r q) - modularHash q.val u (r q)) h
    simp only [fill, Function.update_self, modular_hash_update] at heq
    have hprod : ((v a : ZMod q.val) - (u a : ZMod q.val)) *
        ((c.val : ZMod q.val) - ((w q a).val : ZMod q.val)) =
        ((v a : ZMod q.val) - (u a : ZMod q.val)) *
        ((c.val : ZMod q.val) - ((z q a).val : ZMod q.val)) := by
      linear_combination heq - hw' + hz'
    have hdiff := mul_left_cancel₀ ha hprod
    have he : ((w q a).val : ZMod q.val) = ((z q a).val : ZMod q.val) := by
      linear_combination -hdiff
    have hva : w q a = z q a := by
      apply Fin.ext
      simpa only [ZMod.val_natCast_of_lt (w q a).isLt,
        ZMod.val_natCast_of_lt (z q a).isLt] using congrArg ZMod.val he
    have hwz : w = z := by
      funext r
      by_cases hr : r = q
      · subst r
        funext b
        by_cases hb : b = a
        · subst b; exact hva
        · simpa [fill, Function.update_apply, hb, Ne.symm hb] using congrFun (congrFun h q) b
      · simpa only [fill, Function.update_of_ne hr] using congrFun h r
    apply Prod.ext
    · exact Subtype.ext hwz
    · rfl
  simpa [S, Fintype.card_prod] using Fintype.card_le_of_injective fill hinj

theorem prime_scalar_card_sum (P : PrimePool) (v u : Vector α) :
    (primeScalarCollisions P v u).card = ∑ q, (fixedPrimeCollisions P q v u).card := by
  classical
  have h := Fintype.card_congr (Equiv.subtypeProdEquivSigmaSubtype
    (fun (q : PrimeIndex P) (w : PoolWeights α P) =>
      modularHash q.val v (w q) = modularHash q.val u (w q)))
  simpa [primeScalarCollisions, fixedPrimeCollisions, Fintype.card_sigma, Fintype.card_subtype] using h

theorem prime_scalar_collision_count_of_lt (P : PrimePool) {M : ℕ}
    (hsize : 4 * M ≤ P.primes.card) (v u : Vector α) (a : α)
    (ha : u a < v a) (hv : v a ≤ 2 ^ M) :
    (primeScalarCollisions P v u).card * 2 ≤ Fintype.card (PrimeSample α P) := by
  classical
  let D := v a - u a
  let B := (Finset.univ : Finset (PrimeIndex P)).filter (fun q => q.val ∣ D)
  let T := Fintype.card (PoolWeights α P)
  have hb : B.card ≤ M := bad_prime_index_count P (Nat.sub_pos_of_lt ha) ((Nat.sub_le _ _).trans hv)
  have hpoint (q : PrimeIndex P) :
      3 * (fixedPrimeCollisions P q v u).card ≤ T + if q.val ∣ D then 2 * T else 0 := by
    by_cases hd : q.val ∣ D
    · have hc : (fixedPrimeCollisions P q v u).card ≤ T := Finset.card_le_univ _
      simp only [hd, if_true]
      omega
    · have hcoeff : (v a : ZMod q.val) - (u a : ZMod q.val) ≠ 0 := by
        rw [← Nat.cast_sub ha.le]
        exact fun hz => hd ((ZMod.natCast_eq_zero_iff D q.val).mp hz)
      have hc := fixed_prime_collision_count P q v u a hcoeff
      have h3 := Nat.mul_le_mul_left (fixedPrimeCollisions P q v u).card (P.three_le _ q.property)
      simp only [hd, if_false, add_zero]
      nlinarith
  have hsum : 3 * (primeScalarCollisions P v u).card ≤ P.primes.card * T + 2 * B.card * T := by
    rw [prime_scalar_card_sum, Finset.mul_sum]
    calc
      _ ≤ ∑ q : PrimeIndex P, (T + if q.val ∣ D then 2 * T else 0) :=
        Finset.sum_le_sum (fun q _ => hpoint q)
      _ = _ := by simp [Finset.sum_add_distrib, Finset.sum_ite, B, mul_assoc, mul_comm, mul_left_comm]
  have hBT := Nat.mul_le_mul_right T ((Nat.mul_le_mul_left 4 hb).trans hsize)
  simp only [Fintype.card_prod, Fintype.card_coe]
  change (primeScalarCollisions P v u).card * 2 ≤ P.primes.card * T
  nlinarith

/-- Lemma 6.4: a pool of at least 4M odd primes gives pair collision probability
 at most one half, including the bad-prime contribution. -/
theorem prime_scalar_collision_count (P : PrimePool) {M : ℕ}
    (hsize : 4 * M ≤ P.primes.card) (v u : Vector α) (hne : v ≠ u)
    (hv : ∀ a, v a ≤ 2 ^ M) (hu : ∀ a, u a ≤ 2 ^ M) :
    (primeScalarCollisions P v u).card * 2 ≤ Fintype.card (PrimeSample α P) := by
  classical
  obtain ⟨a, ha⟩ : ∃ a, v a ≠ u a := by
    by_contra! h
    exact hne (funext h)
  rcases lt_or_gt_of_ne ha with hlt | hgt
  · have h := prime_scalar_collision_count_of_lt P hsize u v a hlt (hu a)
    have hs : primeScalarCollisions P u v = primeScalarCollisions P v u := by
      ext s; simp [primeScalarCollisions, eq_comm]
    simpa [hs] using h
  · exact prime_scalar_collision_count_of_lt P hsize v u a hgt (hv a)

theorem prime_pair_collision_count (P : PrimePool) {M : ℕ}
    (hsize : 4 * M ≤ P.primes.card) (t : ℕ) (v u : Vector α)
    (hv : ∀ a, v a ≤ 2 ^ M) (hu : ∀ a, u a ≤ 2 ^ M) :
    (primePairCollisions P t v u).card * 2 ^ t ≤ Fintype.card (PrimeSample α P) ^ t := by
  classical
  by_cases h : v = u
  · simp [primePairCollisions, h]
  · rw [primePairCollisions, if_neg h, Fintype.card_piFinset_const, ← mul_pow]
    exact Nat.pow_le_pow_left (prime_scalar_collision_count P hsize v u h hv hu) t

theorem prime_bad_sample_count (P : PrimePool) {M : ℕ}
    (hsize : 4 * M ≤ P.primes.card) (t : ℕ) (v : Fin M → Vector α)
    (hv : ∀ i a, v i a ≤ 2 ^ M) :
    (primeBadSamples P t v).card * 2 ^ t ≤ M.choose 2 * Fintype.card (PrimeSample α P) ^ t := by
  classical
  calc
    _ ≤ (∑ p ∈ orderedPairs M, (primePairCollisions P t (v p.1) (v p.2)).card) * 2 ^ t :=
      Nat.mul_le_mul_right _ Finset.card_biUnion_le
    _ = ∑ p ∈ orderedPairs M, (primePairCollisions P t (v p.1) (v p.2)).card * 2 ^ t :=
      Finset.sum_mul ..
    _ ≤ ∑ _p ∈ orderedPairs M, Fintype.card (PrimeSample α P) ^ t :=
      Finset.sum_le_sum (fun p _ => prime_pair_collision_count P hsize t _ _ (hv p.1) (hv p.2))
    _ = _ := by simp

theorem prime_pair_mem_iff (P : PrimePool) {t : ℕ} (v u : Vector α)
    (W : Fin t → PrimeSample α P) :
    W ∈ primePairCollisions P t v u ↔ v ≠ u ∧ primeFingerprint P v W = primeFingerprint P u W := by
  classical
  have hv (s : PrimeSample α P) :
      primeHash P v s = primeHash P u s ↔ modularHash s.1.val v (s.2 s.1) = modularHash s.1.val u (s.2 s.1) := by
    letI : NeZero s.1.val := ⟨(P.prime _ s.1.property).ne_zero⟩
    exact (ZMod.val_injective s.1.val).eq_iff
  by_cases h : v = u
  · simp [primePairCollisions, h]
  · simp [primePairCollisions, h, Fintype.mem_piFinset, primeScalarCollisions,
      primeFingerprint, funext_iff, hv]

theorem prime_collision_free (P : PrimePool) {M t : ℕ} (v : Fin M → Vector α)
    (W : Fin t → PrimeSample α P) (hW : W ∉ primeBadSamples P t v) :
    ∀ i j, primeFingerprint P (v i) W = primeFingerprint P (v j) W → v i = v j := by
  classical
  intro i j heq
  by_contra hne
  have hij : i ≠ j := by intro h; exact hne (congrArg v h)
  rcases lt_or_gt_of_ne hij with hlt | hgt
  · apply hW
    exact Finset.mem_biUnion.mpr ⟨(i, j), by simp [orderedPairs, hlt],
      (prime_pair_mem_iff P _ _ _).mpr ⟨hne, heq⟩⟩
  · apply hW
    exact Finset.mem_biUnion.mpr ⟨(j, i), by simp [orderedPairs, hgt],
      (prime_pair_mem_iff P _ _ _).mpr ⟨Ne.symm hne, heq.symm⟩⟩

/-- Theorem 6.5(a): computed modular DAG outputs agree with the path-vector specification. -/
theorem modular_computed_eq (P : PrimePool) {n t : ℕ} (N : Network α n)
    (W : Fin t → PrimeSample α P) :
    modularComputedSketches P N W = (vectors N).map (fun v => primeFingerprint P v W) := by
  rw [vectors, Multiset.map_map]
  apply Multiset.map_congr rfl
  intro i _
  funext j
  exact congrArg ZMod.val (modular_eval_eq N ((W j).2 (W j).1) i)

/-- Theorem 6.5(b): every modular output is a deterministic lower bound. -/
theorem modular_computed_le (P : PrimePool) {m n t : ℕ} (N : Network α m) (N' : Network α n)
    (W : Fin t → PrimeSample α P) : modularComputedDistance P N N' W ≤ muDistance N N' := by
  simp only [modularComputedDistance, modular_computed_eq, muDistance]
  exact distance_map_le _ _ _

/-- Theorem 6.5(c): absence of observed unequal-vector collisions gives exactness. -/
theorem modular_exact_of_not_bad (P : PrimePool) {m n t : ℕ} (N : Network α m) (N' : Network α n)
    (W : Fin t → PrimeSample α P) (hW : W ∉ primeBadSamples P t (jointFamily N N')) :
    modularComputedDistance P N N' W = muDistance N N' := by
  simp only [modularComputedDistance, modular_computed_eq, muDistance]
  apply distance_map_eq_of_injOn
  intro v hv u hu heq
  obtain ⟨i, hi⟩ := exists_joint_index N N' hv
  obtain ⟨j, hj⟩ := exists_joint_index N N' hu
  have h := prime_collision_free P (jointFamily N N') W hW i j
  simpa [hi, hj] using h (by simpa [hi, hj] using heq)

/-- Theorem 6.5(d): full finite failure bound for actual modular network recurrences. -/
theorem modular_network_failure_count (P : PrimePool) {m n : ℕ}
    (N : Network α m) (N' : Network α n) (hsize : 4 * (m + n) ≤ P.primes.card) (t : ℕ) :
    (modularFailureSamples P N N' t).card * 2 ^ t ≤
      (m + n).choose 2 * Fintype.card (PrimeSample α P) ^ t := by
  classical
  have hsub : modularFailureSamples P N N' t ⊆ primeBadSamples P t (jointFamily N N') := by
    intro W hW
    by_contra hbad
    exact (Finset.mem_filter.mp hW).2 (modular_exact_of_not_bad P N N' W hbad)
  have hv : ∀ i a, jointFamily N N' i a ≤ 2 ^ (m + n) := by
    intro i
    refine Fin.addCases ?_ ?_ i
    · intro j a
      simpa [jointFamily] using pathCount_le_power (M := m + n) N (by omega) j a
    · intro j a
      simpa [jointFamily] using pathCount_le_power (M := m + n) N' (by omega) j a
  exact (Nat.mul_le_mul_right _ (Finset.card_le_card hsub)).trans
    (prime_bad_sample_count P hsize t (jointFamily N N') hv)

theorem prime_sample_card_pos (P : PrimePool) (hP : 0 < P.primes.card) :
    0 < Fintype.card (PrimeSample α P) := by
  obtain ⟨p, hp⟩ := Finset.card_pos.mp hP
  apply Fintype.card_pos_iff.mpr
  exact ⟨(⟨p, hp⟩, fun q _ => ⟨0, lt_of_lt_of_le (by decide : 0 < 3) (P.three_le _ q.property)⟩)⟩

/-- Theorem 6.5(d), probability form: independent rounds give error at most C(M,2)/2^t. -/
theorem modular_network_failure_probability (P : PrimePool) {m n : ℕ}
    (N : Network α m) (N' : Network α n) (hsize : 4 * (m + n) ≤ P.primes.card)
    (hP : 0 < P.primes.card) (t : ℕ) :
    ((modularFailureSamples P N N' t).card : ℚ) /
      (Fintype.card (PrimeSample α P) ^ t : ℕ) ≤ ((m + n).choose 2 : ℚ) / (2 ^ t : ℕ) := by
  have hcard := prime_sample_card_pos (α := α) P hP
  have htotal : (0 : ℚ) < (Fintype.card (PrimeSample α P) ^ t : ℕ) := by positivity
  have hpower : (0 : ℚ) < (2 ^ t : ℕ) := by positivity
  apply (div_le_div_iff₀ htotal hpower).mpr
  exact_mod_cast modular_network_failure_count P N N' hsize t

/-- Theorem 6.5(e): retaining extra modular coordinates improves the lower bound. -/
theorem modular_computed_refines (P : PrimePool) {m n s t : ℕ}
    (N : Network α m) (N' : Network α n) (W : Fin t → PrimeSample α P) (ρ : Fin s → Fin t) :
    modularComputedDistance P N N' (fun j => W (ρ j)) ≤ modularComputedDistance P N N' W := by
  simp only [modularComputedDistance, modular_computed_eq]
  exact distance_refinement (vectors N) (vectors N')
    (fun v => primeFingerprint P v W) (fun z j => z (ρ j))

/-- Lemma 6.6: every stored residue is smaller than its selected prime. -/
theorem modular_scalar_bound (P : PrimePool) {n : ℕ} (N : Network α n)
    (s : PrimeSample α P) (i : Fin n) :
    (eval N (fun a => ((s.2 s.1 a).val : ZMod s.1.val)) i).val < s.1.val := by
  letI : NeZero s.1.val := ⟨(P.prime _ s.1.property).ne_zero⟩
  exact ZMod.val_lt _

end MuFingerprint
