import CladeUncertainty.Laws

namespace CladeUncertainty

theorem occurrences_append (s : ℤ) (xs ys : List ℤ) :
    occurrences s (xs ++ ys) = occurrences s xs + occurrences s ys := by
  induction xs with
  | nil => simp [occurrences]
  | cons x xs ih => simp only [List.cons_append, occurrences, ih]; omega

theorem occurrences_translate (s a : ℤ) (xs : List ℤ) :
    occurrences s (xs.map fun x => a + x) = occurrences (s - a) xs := by
  induction xs with
  | nil => simp [occurrences]
  | cons x xs ih =>
    simp only [List.map_cons, occurrences, ih]
    have eq : a + x = s ↔ x = s - a := by omega
    simp only [eq]

/-- The integer DP computes the exact labelled-sign multiplicities. -/
theorem ways_correct (xs : List ℤ) (s : ℤ) :
    ways xs s = occurrences s (signedSums xs) := by
  induction xs generalizing s with
  | nil => simp [ways, occurrences, signedSums, eq_comm]
  | cons a xs ih =>
    simp only [ways, signedSums, occurrences_append, occurrences_translate,
      ih, sub_neg_eq_add]

theorem signed_sums_length (xs : List ℤ) : (signedSums xs).length = 2 ^ xs.length := by
  induction xs with
  | nil => simp [signedSums]
  | cons a xs ih =>
    simp only [signedSums, List.length_append, List.length_map, List.length_cons, ih, pow_succ]
    omega

private theorem translated_sum (xs : List ℤ) (a : ℤ) :
    (xs.map fun x => a + x).sum = xs.length * a + xs.sum := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one, ih]
    ring

theorem signed_sums_mean_zero (xs : List ℤ) : (signedSums xs).sum = 0 := by
  induction xs with
  | nil => simp [signedSums]
  | cons a xs ih =>
    rw [signedSums, List.sum_append, translated_sum, translated_sum, ih]
    ring

private theorem square_sum_cons (a : ℤ) (xs : List ℤ) :
    squareSum (a :: xs) = a ^ 2 + squareSum xs := by simp [squareSum]

private theorem square_sum_append (xs ys : List ℤ) :
    squareSum (xs ++ ys) = squareSum xs + squareSum ys := by
  simp [squareSum]

private theorem translated_squares (xs : List ℤ) (a : ℤ) :
    squareSum (xs.map fun x => a + x) =
      squareSum xs + 2 * a * xs.sum + xs.length * a ^ 2 := by
  induction xs with
  | nil => simp [squareSum]
  | cons x xs ih =>
    simp only [List.map_cons, square_sum_cons, List.sum_cons,
      List.length_cons, Nat.cast_add, Nat.cast_one, ih]
    ring

/-- Conditional on locus magnitudes, the exact variance of the signed total
is the sum of squared magnitudes. This is the undivided integer identity. -/
theorem signed_sums_second_moment (xs : List ℤ) :
    squareSum (signedSums xs) = (2 : ℤ) ^ xs.length * squareSum xs := by
  induction xs with
  | nil => simp [signedSums, squareSum]
  | cons a xs ih =>
    simp only [signedSums, square_sum_append, translated_squares,
      signed_sums_mean_zero, signed_sums_length, ih, square_sum_cons,
      List.length_cons, Nat.cast_pow, Nat.cast_ofNat, pow_succ]
    ring

theorem conditional_variance (xs : List ℤ) :
    (squareSum (signedSums xs) : ℚ) / (signedSums xs).length = (squareSum xs : ℚ) := by
  rw [signed_sums_second_moment, signed_sums_length]
  have nonzero : (2 : ℚ) ^ xs.length ≠ 0 := pow_ne_zero _ (by norm_num)
  push_cast
  exact mul_div_cancel_left₀ _ nonzero

theorem conditional_mean_variance (xs : List ℤ) :
    ((squareSum (signedSums xs) : ℚ) / (signedSums xs).length) / (xs.length : ℚ) ^ 2 =
      (squareSum xs : ℚ) / (xs.length : ℚ) ^ 2 := by
  rw [conditional_variance]

theorem signed_sum_bound (xs : List ℤ) (s : ℤ) (hs : s ∈ signedSums xs) :
    |s| ≤ absoluteBudget xs := by
  induction xs generalizing s with
  | nil =>
    have h : s = 0 := by simpa [signedSums] using hs
    subst s
    simp [absoluteBudget]
  | cons a xs ih =>
    simp only [signedSums, List.mem_append, List.mem_map] at hs
    rcases hs with ⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩
    · calc
        |a + x| ≤ |a| + |x| := abs_add_le a x
        _ ≤ |a| + absoluteBudget xs := add_le_add le_rfl (ih x hx)
        _ = absoluteBudget (a :: xs) := by simp [absoluteBudget]
    · calc
        |-a + x| ≤ |a| + |x| := by simpa only [abs_neg] using abs_add_le (-a) x
        _ ≤ |a| + absoluteBudget xs := add_le_add le_rfl (ih x hx)
        _ = absoluteBudget (a :: xs) := by simp [absoluteBudget]

private theorem occurrences_zero_of_not_mem (xs : List ℤ) (s : ℤ) (hs : s ∉ xs) :
    occurrences s xs = 0 := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    have hx : x ≠ s := fun h => hs (List.mem_cons.mpr (Or.inl h.symm))
    have ht : s ∉ xs := fun h => hs (List.mem_cons_of_mem x h)
    simp only [occurrences, if_neg hx, zero_add, ih ht]

theorem ways_zero_outside_budget (xs : List ℤ) (s : ℤ) (h : absoluteBudget xs < |s|) :
    ways xs s = 0 := by
  rw [ways_correct]
  apply occurrences_zero_of_not_mem
  intro hs
  exact (not_le_of_gt h) (signed_sum_bound xs s hs)

/-- Applied to uniform labelled sign vectors (represented by their positions
in signedSums), this is the exact, tie-conservative conditional rejection bound. -/
theorem sign_rank_calibration (xs : List ℤ) (k : ℕ) :
    (rejected (fun i : Fin (signedSums xs).length =>
      ((signedSums xs).get i).natAbs) k).card ≤ k :=
  rank_calibration _ k

end CladeUncertainty
