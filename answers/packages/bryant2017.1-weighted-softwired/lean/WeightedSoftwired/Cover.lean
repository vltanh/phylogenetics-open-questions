module

public import WeightedSoftwired.Synthesis

@[expose] public section

namespace WeightedSoftwired

variable {A E : Type*} [DecidableEq A] {T U : Display A E} {k j : ℕ}

theorem at_same_root (P : Finset E) {s : A} (ht : feasible T s k) (hu : feasible U s j) :
    feasible (.attach T P U) s (k+j) :=
  ⟨k,j,s,ht,hu,by simp [delta]⟩

theorem at_free_root (P : Finset E)
    (ht : ∀ s, feasible T s k) (hu : ∀ s, feasible U s j)
    (st : observed T → ∃ s m, feasible T s m ∧ m < k)
    (su : observed U → ∃ s m, feasible U s m ∧ m < j)
    (h : observed (.attach T P U)) :
    ∃ s n, feasible (.attach T P U) s n ∧ n < k+j := by
  rcases h with h | h
  · obtain ⟨s,m,hsm,hlt⟩ := st h
    exact ⟨s,m+j,at_same_root P hsm (hu s),by omega⟩
  · obtain ⟨s,m,hsm,hlt⟩ := su h
    exact ⟨s,k+m,at_same_root P (ht s) hsm,by omega⟩

theorem at_fresh_root (P : Finset E) {s t : A} (ht : feasible T s k) (hu : feasible U t j) :
    feasible (.attach T P U) s (k+(j+1)) :=
  ⟨k,j,t,ht,hu,by unfold delta; split <;> omega⟩

variable [Fintype A] {f g : A → ℝ}

theorem spike_formula (s : A) (k : ℕ) :
    spike s k = fun a => if a = s then unitMass A ^ k else 0 := rfl

theorem cover_copy (P : Finset E) (ht : Cover T f) (hu : Cover U g) :
    Cover (.attach T P U) (fun s => f s * g s) := by
  cases ht with
  | zero =>
    simp only [zero_mul]
    exact .zero
  | fixed s k hs =>
    cases hu with
    | zero =>
      simp only [mul_zero]
      exact .zero
    | fixed t j hj =>
      by_cases h : s = t
      · subst t
        have hm : (fun a => spike s k a * spike s j a) = spike s (k+j) := by
          funext a
          by_cases ha : a = s <;> simp [spike,ha,pow_add]
        rw [hm]
        exact .fixed s (k+j) (at_same_root P hs hj)
      · have hm : (fun a => spike s k a * spike t j a) = fun _ => 0 := by
          funext a
          by_cases ha : a = s
          · subst a
            simp [spike, h]
          · simp [spike, ha]
        rw [hm]
        exact .zero
    | free j hj _ =>
      simpa [spike_formula, pow_add, ite_mul] using
        (Cover.fixed (T := .attach T P U) s (k+j) (at_same_root P hs (hj s)))
  | free k hk sk =>
    cases hu with
    | zero =>
      simp only [mul_zero]
      exact .zero
    | fixed t j hj =>
      simpa [spike_formula, pow_add, mul_ite] using
        (Cover.fixed (T := .attach T P U) t (k+j) (at_same_root P (hk t) hj))
    | free j hj sj =>
      simpa only [pow_add] using
        (Cover.free (T := .attach T P U) (k+j) (fun s => at_same_root P (hk s) (hj s))
          (at_free_root P hk hj sk sj))

theorem cover_reset [Nontrivial A] (P : Finset E) (ht : Cover T f) (hu : Cover U g) :
    Cover (.attach T P U) (fun s => f s * average g) := by
  cases hu with
  | zero =>
    simp only [average_const, mul_zero]
    exact .zero
  | fixed t j hj =>
    rw [average_spike]
    cases ht with
    | zero =>
      simp only [zero_mul]
      exact .zero
    | fixed s k hk =>
      simpa [spike_formula, pow_add, ite_mul] using
        (Cover.fixed (T := .attach T P U) s (k+(j+1)) (at_fresh_root P hk hj))
    | free k hk _ =>
      have hsave : observed (.attach T P U) → ∃ s n,
          feasible (.attach T P U) s n ∧ n < k+(j+1) :=
        fun _ => ⟨t,k+j,at_same_root P (hk t) hj,by omega⟩
      simpa only [pow_add] using
        (Cover.free (T := .attach T P U) (k+(j+1))
          (fun s => at_fresh_root P (hk s) hj) hsave)
  | free j hj sj =>
    rw [average_const]
    exact cover_copy P ht (.free j hj sj)

theorem cover_limit [Nontrivial A] (hobs : observed T) (p : ℕ) (hp : pars T p)
    (hc : Cover T f) : average f ≤ unitMass A ^ (p+1) := by
  cases hc with
  | zero =>
    rw [average_const]
    exact pow_nonneg (unit_nonneg A) _
  | fixed s k hk =>
    rw [average_spike]
    exact pow_le_pow_of_le_one (unit_nonneg A) (unit_le A)
      (Nat.add_le_add_right (hp.2 s k hk) 1)
  | free k _ hsave =>
    obtain ⟨s, j, hj, hjk⟩ := hsave hobs
    rw [average_const]
    exact pow_le_pow_of_le_one (unit_nonneg A) (unit_le A)
      (Nat.succ_le_iff.mpr (lt_of_le_of_lt (hp.2 s j hj) hjk))

end WeightedSoftwired
