import CompressedDCT.Assembly
import CompressedDCT.Validity

namespace CompressedDCT

/-- Restricting to the unprocessed suffix gives exactly a valid local clock. -/
theorem tail_clock_valid {N p : ℕ} {u : Profile} (hu : ClockValid N u) :
    ClockValid (N - p) (tailProfile p u) := by
  constructor
  · intro j hj
    exact hu.1 (p + j) (by omega)
  · intro i j hij hj
    exact hu.2 (p + i) (p + j) (by omega) (by omega)

/-- The source's next-time lower bound yields the full suffix gap precondition. -/
theorem suffix_baseline {N p k : ℕ} {u : Profile} (hu : ClockValid N u)
    (start : k ≤ u p) :
    ∀ j, j < N - p → k + j ≤ u (p + j) := by
  intro j hj
  have h := clock_spacing hu (i := p) (j := p + j) (by omega) (by omega)
  have e : p + j - p = j := by omega
  rw [e] at h
  omega

/-- The concrete later-phase stable push never lowers any clock coordinate. -/
theorem offset_raised_ge (N p r : ℕ) (u : Profile) (j : ℕ) :
    u j ≤ offsetRaised N p r u j := by
  by_cases h : p ≤ j ∧ j < N
  · have e : p + (j - p) = j := Nat.add_sub_of_le h.1
    simp only [offsetRaised, splice, if_pos h, raised, tailProfile, e]
    exact le_max_left _ _
  · simp [offsetRaised, splice, h]

/-- In particular, every previously fixed rank keeps exactly its timestamp. -/
theorem offset_raised_prefix {N p r j : ℕ} (u : Profile) (hj : j < p) :
    offsetRaised N p r u j = u j := by
  simp [offsetRaised, splice, show ¬p ≤ j by omega]

/-- The global clock is valid after a stable push on any unprocessed suffix.
No cleared-prefix lower-bound premise is required. -/
theorem offset_raised_clock_valid {N : ℕ} {u : Profile}
    (hu : ClockValid N u) (p r : ℕ) :
    ClockValid N (offsetRaised N p r u) := by
  constructor
  · intro j hj
    exact lt_of_lt_of_le (hu.1 j hj) (offset_raised_ge N p r u j)
  · intro i j hij hj
    have hi : i < N := by omega
    by_cases hpi : p ≤ i
    · have hpj : p ≤ j := by omega
      have ei : p + (i - p) = i := Nat.add_sub_of_le hpi
      have ej : p + (j - p) = j := Nat.add_sub_of_le hpj
      simpa only [offsetRaised, splice, if_pos (show p ≤ i ∧ i < N from ⟨hpi, hi⟩),
        if_pos (show p ≤ j ∧ j < N from ⟨hpj, hj⟩), raised, tailProfile, ei, ej] using
        (max_lt_max (hu.2 i j hij hj) (show r + (i - p) < r + (j - p) by omega))
    · have hprefix : offsetRaised N p r u i = u i :=
        offset_raised_prefix u (by omega)
      rw [hprefix]
      exact lt_of_lt_of_le (hu.2 i j hij hj) (offset_raised_ge N p r u j)

/-- Reindexing the changed suffix accounts for exactly its clock increments. -/
theorem splice_cost {N p : ℕ} (hp : p ≤ N) (u v : Profile) :
    (∑ j ∈ Finset.range N, (splice N p u v j - u j)) =
      ∑ j ∈ Finset.range (N - p), (v j - u (p + j)) := by
  have hsplit : (∑ j ∈ Finset.range N, (splice N p u v j - u j)) =
      (∑ j ∈ Finset.range p, (splice N p u v j - u j)) +
      ∑ j ∈ Finset.range (N - p), (splice N p u v (p + j) - u (p + j)) := by
    rw [← Finset.sum_range_add, Nat.add_sub_of_le hp]
  rw [hsplit]
  have zero : (∑ j ∈ Finset.range p, (splice N p u v j - u j)) = 0 := by
    apply Finset.sum_eq_zero
    intro j hj
    have h : ¬p ≤ j := by have := Finset.mem_range.mp hj; omega
    simp [splice, h]
  rw [zero, zero_add]
  apply Finset.sum_congr rfl
  intro j hj
  have hlt : p + j < N := by have := Finset.mem_range.mp hj; omega
  simp [splice, hlt]

/-- A stable suffix push has a legal unit expansion of its exact increment cost. -/
theorem offset_raised_path {N p r : ℕ} {u : Profile}
    (hu : ClockValid N u) (hp : p ≤ N) :
    ClockPath N u (offsetRaised N p r u)
      (∑ j ∈ Finset.range (N - p),
        (raised r (tailProfile p u) j - tailProfile p u j)) := by
  have path := suffix_path hu (offset_raised_clock_valid hu p r)
    (fun j _ => offset_raised_ge N p r u j)
  have endpoint : suffix N 0 u (offsetRaised N p r u) = offsetRaised N p r u := by
    funext j
    by_cases hj : j < N
    · simp [suffix, hj]
    · simp [suffix, offsetRaised, splice, hj]
  rw [endpoint] at path
  have cost := splice_cost hp u (raised r (tailProfile p u))
  simpa only [offsetRaised, cost, tailProfile] using path

/-- The whole absent-time interval at an arbitrary target phase has the same
full raw clock state and source cost, and an honest legal unit expansion. -/
theorem suffix_gap_compression {N p k s : ℕ} {u : Profile}
    (hu : ClockValid N u) (hp : p ≤ N)
    (lower : ∀ j, j < N - p → k + j ≤ u (p + j)) :
    splice N p u (sweep k s (tailProfile p u)) = offsetRaised N p (k + s) u ∧
    sweepCharge (N - p) k s (tailProfile p u) =
      (∑ j ∈ Finset.range (N - p),
        (raised (k + s) (tailProfile p u) j - tailProfile p u j)) ∧
    ClockPath N u (offsetRaised N p (k + s) u)
      (sweepCharge (N - p) k s (tailProfile p u)) := by
  have cost := general_gap_cost (N := N - p) (u := tailProfile p u) (s := s) lower
  refine ⟨?_, cost, ?_⟩
  · funext j
    by_cases hj : p ≤ j ∧ j < N
    · simpa only [offsetRaised, splice, if_pos hj] using
        sweep_on_domain (N := N - p) (u := tailProfile p u) (s := s) lower
          (j - p) (by omega)
    · simp [offsetRaised, splice, hj]
  · rw [cost]
    exact offset_raised_path hu hp

/-- Height control for the concrete suffix update uses exactly the target's
remaining number of internal vertices. -/
theorem offset_raised_height {N p r m : ℕ} {u : Profile}
    (bound : ∀ j, j < N → u j ≤ m) (room : r + (N - p) ≤ m + 1) :
    ∀ j, j < N → offsetRaised N p r u j ≤ m := by
  intro j hj
  by_cases hpj : p ≤ j
  · have e : p + (j - p) = j := Nat.add_sub_of_le hpj
    simp only [offsetRaised, splice, if_pos (show p ≤ j ∧ j < N from ⟨hpj, hj⟩), raised, tailProfile, e]
    exact max_le (bound j hj) (by omega)
  · simpa [offsetRaised, splice, hpj] using bound j hj

/-- Every endpoint of a clock expansion remains a valid raw discrete tree. -/
theorem clock_path_dct_valid {α : Type*} {N k : ℕ} {u v : Profile}
    {t : Shape α} (path : ClockPath N u v k) (valid : DCTValid N u t) :
    DCTValid N v t := by
  cases path with
  | refl => exact valid
  | snoc path step => exact ⟨valid.1, valid.2.1, valid.2.2.1, step.2.1⟩

/-- Lowering one rank to any positive time above every earlier rank is valid.
The upper side follows from the original clock and the fact that this is a decrease. -/
theorem lower_clock_valid {N i r : ℕ} {u : Profile} (hu : ClockValid N u)
    (positive : 0 < r) (decrease : r ≤ u i)
    (above : ∀ j, j < i → u j < r) :
    ClockValid N (Function.update u i r) := by
  constructor
  · intro j hj
    by_cases e : j = i
    · subst j; simpa using positive
    · simpa [Function.update, e] using hu.1 j hj
  · intro j k hjk hk
    by_cases ej : j = i
    · subst j
      have ek : k ≠ i := by omega
      have h := hu.2 i k hjk hk
      simpa [Function.update, ek] using lt_of_le_of_lt decrease h
    · by_cases ek : k = i
      · subst k
        simpa [Function.update, ej] using above j hjk
      · simpa [Function.update, ej, ek] using hu.2 j k hjk hk

/-- A concrete downward jump, including the final target-time jump, expands
legally without enumerating the empty integer times in its construction. -/
theorem lower_clock_path {N i r : ℕ} {u : Profile} (hu : ClockValid N u)
    (hi : i < N) (positive : 0 < r) (decrease : r ≤ u i)
    (above : ∀ j, j < i → u j < r) :
    ClockPath N u (Function.update u i r) (u i - r) := by
  have endpoint := lower_clock_valid hu positive decrease above
  have restore : Function.update u i (r + (u i - r)) = u := by
    rw [Nat.add_sub_of_le decrease]
    funext j
    by_cases e : j = i
    · subst j; simp
    · simp [Function.update, e]
  have start : ClockValid N (Function.update u i (r + (u i - r))) := by
    rw [restore]
    exact hu
  simpa only [restore] using length_block_down hi endpoint start

/-- Jumping immediately above the occupied predecessor supplies precisely
the consecutive-time condition required by the next rank/NNI event. -/
theorem predecessor_pull {N i : ℕ} {u : Profile} (hu : ClockValid N u)
    (hi : i + 1 < N) :
    ClockPath N u (Function.update u (i + 1) (u i + 1))
      (u (i + 1) - (u i + 1)) ∧
    (Function.update u (i + 1) (u i + 1)) (i + 1) =
      (Function.update u (i + 1) (u i + 1)) i + 1 := by
  constructor
  · apply lower_clock_path hu hi (by omega)
    · have h := hu.2 i (i + 1) (by omega) hi
      omega
    · intro j hj
      by_cases e : j = i
      · subst j; omega
      · have hlt : j < i := by omega
        have h := hu.2 j i hlt (by omega)
        omega
  · simp [Function.update, show i ≠ i + 1 by omega]

end CompressedDCT
