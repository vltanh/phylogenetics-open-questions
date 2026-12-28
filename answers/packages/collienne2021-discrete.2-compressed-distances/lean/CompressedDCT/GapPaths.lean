import CompressedDCT.Topology

namespace CompressedDCT

theorem clock_path_append {N p q : ℕ} {u v w : Profile}
    (hp : ClockPath N u v p) (hq : ClockPath N v w q) :
    ClockPath N u w (p + q) := by
  induction hq with
  | refl => simpa using hp
  | snoc hq hs ih => simpa [Nat.add_assoc] using ClockPath.snoc ih hs

/-- Every intermediate high-to-low update is itself a valid raw-tree clock. -/
theorem suffix_clock_valid {N : ℕ} {u v : Profile}
    (hu : ClockValid N u) (hv : ClockValid N v)
    (inc : ∀ j, j < N → u j ≤ v j) (k : ℕ) :
    ClockValid N (suffix N k u v) := by
  constructor
  · intro j hj
    by_cases hkj : k ≤ j
    · simpa [suffix, hkj, hj] using hv.1 j hj
    · simpa [suffix, hkj, hj] using hu.1 j hj
  · intro i j hij hj
    have hi : i < N := by omega
    by_cases hki : k ≤ i
    · have hkj : k ≤ j := by omega
      simpa [suffix, hki, hkj, hi, hj] using hv.2 i j hij hj
    · by_cases hkj : k ≤ j
      · have h := lt_of_lt_of_le (hu.2 i j hij hj) (inc j hj)
        simpa [suffix, hki, hkj, hi, hj] using h
      · simpa [suffix, hki, hkj, hi, hj] using hu.2 i j hij hj

/-- Each high-to-low gap block has exactly the required unit expansion. -/
theorem suffix_block {N k : ℕ} {u v : Profile}
    (hu : ClockValid N u) (hv : ClockValid N v)
    (inc : ∀ j, j < N → u j ≤ v j) (hk : k < N) :
    ClockPath N (suffix N (k + 1) u v) (suffix N k u v) (v k - u k) := by
  let w := suffix N (k + 1) u v
  have hstart : Function.update w k (u k) = w := by
    funext j
    by_cases e : j = k
    · subst j
      simp [w, suffix]
    · simp [Function.update, e]
  have hfinish : Function.update w k (u k + (v k - u k)) = suffix N k u v := by
    funext j
    by_cases e : j = k
    · subst j
      simp [suffix, hk, Nat.add_sub_of_le (inc k hk)]
    · have iff : (k + 1 ≤ j ∧ j < N) ↔ (k ≤ j ∧ j < N) := by omega
      simp only [Function.update_of_ne e, w, suffix]
      simp only [iff]
  have ha : ClockValid N (Function.update w k (u k)) := by
    rw [hstart]
    exact suffix_clock_valid hu hv inc (k + 1)
  have hb : ClockValid N (Function.update w k (u k + (v k - u k))) := by
    rw [hfinish]
    exact suffix_clock_valid hu hv inc k
  simpa [hstart, hfinish] using length_block_up hk ha hb

/-- The stable push on a full arbitrary-size tree has a legal path of exact L1 cost. -/
theorem suffix_path {N : ℕ} {u v : Profile}
    (hu : ClockValid N u) (hv : ClockValid N v)
    (inc : ∀ j, j < N → u j ≤ v j) :
    ClockPath N u (suffix N 0 u v)
      (∑ j ∈ Finset.range N, (v j - u j)) := by
  have h : ∀ k, k ≤ N →
      ClockPath N (suffix N k u v) (suffix N 0 u v)
        (∑ j ∈ Finset.range k, (v j - u j)) := by
    intro k
    induction k with
    | zero => intro hk; simpa using ClockPath.refl (N := N) (suffix N 0 u v)
    | succ k ih =>
        intro hk
        have hk' : k < N := by omega
        have p := suffix_block hu hv inc hk'
        have q := ih (by omega)
        have pq := clock_path_append p q
        simpa [Finset.sum_range_succ, Nat.add_comm] using pq
  have hstart : suffix N N u v = u := by
    funext j
    simp only [suffix]
    rw [if_neg (by omega)]
  simpa [hstart] using h N (le_refl N)

/-- Gap compression preserves the source's endpoint and its exact unit cost,
and constructs an honest path of raw-tree clock changes. -/
theorem gap_compression {N : ℕ} {u : Profile} (hu : ClockValid N u)
    (k s : ℕ) :
    sweep k s (raised k u) = raised (k + s) u ∧
    sweepCharge N k s (raised k u) =
      ∑ j ∈ Finset.range N, (raised (k + s) u j - raised k u j) ∧
    ClockPath N (raised k u)
      (suffix N 0 (raised k u) (raised (k + s) u))
      (sweepCharge N k s (raised k u)) := by
  have hstate := sweep_raised k s u
  have inc : ∀ j, j < N → raised k u j ≤ raised (k + s) u j := by
    intro j hj
    unfold raised
    exact max_le_max (le_refl _) (by omega)
  have hmass := sweep_mass N k s (raised k u)
  rw [hstate] at hmass
  have hdiff : (∑ j ∈ Finset.range N,
      (raised (k + s) u j - raised k u j)) + mass N (raised k u) =
      mass N (raised (k + s) u) := by
    unfold mass
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j hj
    exact Nat.sub_add_cancel (inc j (Finset.mem_range.mp hj))
  have hcost : sweepCharge N k s (raised k u) =
      ∑ j ∈ Finset.range N, (raised (k + s) u j - raised k u j) := by omega
  refine ⟨hstate, hcost, ?_⟩
  rw [hcost]
  exact suffix_path (raised_clock_valid hu k) (raised_clock_valid hu (k + s)) inc

/-- Raw-tree legality is inherited at every vertex of every clock path. -/
theorem clock_path_timed_end {α : Type*} {N k : ℕ} {u v : Profile}
    (p : ClockPath N u v k) (hu : ClockValid N u)
    (t : Shape α) (ht : Ranked N t) : Timed v t := by
  cases p with
  | refl => exact clock_gives_timed hu t ht
  | snoc p h => exact clock_gives_timed h.2.1 t ht

end CompressedDCT
