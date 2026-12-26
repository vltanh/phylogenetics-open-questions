import HistoryPruning.Defs

open scoped BigOperators

namespace HistoryPruning

@[simp] theorem flip_flip (p : Order3) : flip (flip p) = p := by cases p <;> rfl

theorem flip_injective : Function.Injective flip := by
  intro a b h
  simpa using congrArg flip h

@[simp] theorem cmp_self (a : ℕ) : cmp a a = .tied := by simp [cmp]

@[simp] theorem cmp_before (a b : ℕ) : cmp a b = .before ↔ a < b := by
  unfold cmp
  split_ifs <;> simp_all

@[simp] theorem cmp_tied (a b : ℕ) : cmp a b = .tied ↔ a = b := by
  unfold cmp
  split_ifs <;> simp_all <;> omega

theorem cmp_swap (a b : ℕ) : cmp b a = flip (cmp a b) := by
  rcases lt_trichotomy a b with h | rfl | h
  · simp [cmp, flip, h, h.ne, h.ne.symm, not_lt_of_ge h.le]
  · simp [cmp, flip]
  · simp [cmp, flip, h, h.ne, h.ne.symm, not_lt_of_ge h.le]

theorem stage_counts (p : Order3) :
    leftCount (stage p) = 1 ∧ rightCount (stage p) = 1 := by
  cases p <;> decide

@[simp] theorem leftCount_append (p q : List Move) :
    leftCount (p ++ q) = leftCount p + leftCount q := by
  induction p with
  | nil => simp [leftCount]
  | cons x p ih => cases x <;> simp [leftCount, ih] <;> omega

@[simp] theorem rightCount_append (p q : List Move) :
    rightCount (p ++ q) = rightCount p + rightCount q := by
  induction p with
  | nil => simp [rightCount]
  | cons x p ih => cases x <;> simp [rightCount, ih] <;> omega

theorem left_path {m n : ℕ} {p : List Move} (hp : p ∈ paths m n) :
    Move.left :: p ∈ paths (m + 1) n := by
  cases n with
  | zero =>
      rw [paths]
      exact List.mem_map.mpr ⟨p, hp, rfl⟩
  | succ n =>
      rw [paths]
      exact List.mem_append.mpr (Or.inl (List.mem_append.mpr
        (Or.inl (List.mem_map.mpr ⟨p, hp, rfl⟩))))

theorem right_path {m n : ℕ} {p : List Move} (hp : p ∈ paths m n) :
    Move.right :: p ∈ paths m (n + 1) := by
  cases m with
  | zero =>
      rw [paths]
      exact List.mem_map.mpr ⟨p, hp, rfl⟩
  | succ m =>
      rw [paths]
      exact List.mem_append.mpr (Or.inl (List.mem_append.mpr
        (Or.inr (List.mem_map.mpr ⟨p, hp, rfl⟩))))

theorem both_path {m n : ℕ} {p : List Move} (hp : p ∈ paths m n) :
    Move.both :: p ∈ paths (m + 1) (n + 1) := by
  rw [paths]
  exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨p, hp, rfl⟩))

theorem path_in_enumeration (p : List Move) :
    p ∈ paths (leftCount p) (rightCount p) := by
  induction p with
  | nil => simp [leftCount, rightCount, paths]
  | cons x p ih =>
      cases x with
      | left => exact left_path ih
      | right => exact right_path ih
      | both => exact both_path ih

theorem path_in_two_two {p : List Move}
    (hl : leftCount p = 2) (hr : rightCount p = 2) : p ∈ paths 2 2 := by
  simpa [hl, hr] using path_in_enumeration p

theorem project_counts {n : ℕ} (i j : Fin n) (a : List (Finset (Fin n))) :
    leftCount (project i j a) = (a.filter (fun c => i ∈ c)).length ∧
    rightCount (project i j a) = (a.filter (fun c => j ∈ c)).length := by
  induction a with
  | nil => simp [project, leftCount, rightCount]
  | cons c a ih =>
      by_cases hi : i ∈ c <;> by_cases hj : j ∈ c <;>
        simp [project, hi, hj, leftCount, rightCount, ih.1, ih.2]

theorem projection_valid {n : ℕ} {a : List (Finset (Fin n))}
    (ha : ValidAlignment a) :
    ValidPairFamily (fun ij => project ij.1 ij.2 a) := by
  intro ij _
  obtain ⟨hl, hr⟩ := project_counts ij.1 ij.2 a
  exact ⟨hl.trans (ha ij.1), hr.trans (ha ij.2)⟩





theorem replicate_counts (m : Move) (k : ℕ) :
    leftCount (List.replicate k m) = k * leftCount [m] ∧
    rightCount (List.replicate k m) = k * rightCount [m] := by
  induction k with
  | zero => simp [leftCount, rightCount]
  | succ k ih =>
      cases m <;> simp_all [List.replicate_succ, leftCount, rightCount]

@[simp] theorem leftCount_replicate (m : Move) (k : ℕ) :
    leftCount (List.replicate k m) = k * leftCount [m] :=
  (replicate_counts m k).1

@[simp] theorem rightCount_replicate (m : Move) (k : ℕ) :
    rightCount (List.replicate k m) = k * rightCount [m] :=
  (replicate_counts m k).2

theorem merge_counts (a b : List ℕ) :
    leftCount (mergeTimes a b) = a.length ∧
    rightCount (mergeTimes a b) = b.length := by
  fun_induction mergeTimes a b <;>
    simp_all [mergeTimes, leftCount, rightCount]

theorem placement_valid {n : ℕ} (a : Placement n) :
    ValidPairFamily (fun ij => placementProjection a ij.1 ij.2) := by
  intro ij _
  simpa [placementProjection] using
    merge_counts [a.first ij.1, a.second ij.1] [a.first ij.2, a.second ij.2]

/-- Constructive bridge from the history order to the actual emitted columns. -/
theorem merge_two_stages (n a b c d : ℕ) (ha : a < n) (hb : b < n) :
    mergeTimes [a, n + c] [b, n + d] = stage (cmp a b) ++ stage (cmp c d) := by
  have hac : a < n + c := by omega
  have had : a < n + d := by omega
  have hbc : b < n + c := by omega
  have hbd : b < n + d := by omega
  rcases lt_trichotomy a b with hab | rfl | hba <;>
    rcases lt_trichotomy c d with hcd | rfl | hdc <;>
    simp_all [mergeTimes, cmp, stage, Nat.not_lt_of_ge] <;>
    split_ifs <;> first | rfl | omega

theorem staged_projection {n : ℕ} (p r : Rank n) (i j : Fin n) :
    placementProjection (stagedPlacement p r) i j =
      stage (rankMatrix p i j) ++ stage (rankMatrix r i j) := by
  exact merge_two_stages n (p i).val (p j).val (r i).val (r j).val
    (p i).isLt (p j).isLt

theorem staged_score {n : ℕ} (g e s : ℚ) (p r : Rank n) :
    placementScore g e s (stagedPlacement p r) =
      completionCost g e s (rankMatrix p) (rankMatrix r) := by
  unfold placementScore familyScore completionCost pairFull
  apply Finset.sum_congr rfl
  intro ij _
  simp only [staged_projection]

theorem staged_valid {n : ℕ} (p r : Matrix n) :
    ValidPairFamily (stagedFamily p r) := by
  intro ij _
  have hp := stage_counts (p ij.1 ij.2)
  have hr := stage_counts (r ij.1 ij.2)
  simp [stagedFamily, hp.1, hp.2, hr.1, hr.2]

theorem pair_prefix_formula (g e δ : ℚ) (p : Order3) :
    pairPrefix g e (2 * (g + e) - δ) p =
      2 * (g + e) - δ * indicator (p = .tied) := by
  cases p <;> simp [pairPrefix, stage, score, indicator] <;> ring

theorem pair_sync (g e s : ℚ) (p : Order3) :
    pairFull g e s p .tied = pairPrefix g e s p := by
  cases p <;> simp [pairFull, pairPrefix, stage, score]

/-- The complete nine-case table, derived from the affine path scorer. -/
theorem pair_exposure_identity (g e δ : ℚ) (p q : Order3) :
    pairFull g e (2 * (g + e) - δ) q (flip p) -
      pairFull g e (2 * (g + e) - δ) p (flip p) =
      (g - δ) * merges p q + δ * splits p q + g * reversals p q := by
  cases p <;> cases q <;>
    simp [pairFull, stage, score, flip, merges, splits, reversals, indicator] <;> ring

theorem pair_exposure_le (g e δ : ℚ) (hδ : 0 ≤ δ) (hg : δ ≤ g)
    (p q : Order3) :
    pairFull g e (2 * (g + e) - δ) p (flip p) ≤
      pairFull g e (2 * (g + e) - δ) q (flip p) := by
  have h := pair_exposure_identity g e δ p q
  cases p <;> cases q <;>
    simp [merges, splits, reversals, indicator] at h <;> linarith

theorem pair_exposure_lt (g e δ : ℚ) (hδ : 0 < δ) (hg : δ < g)
    (p q : Order3) (hne : p ≠ q) :
    pairFull g e (2 * (g + e) - δ) p (flip p) <
      pairFull g e (2 * (g + e) - δ) q (flip p) := by
  have h := pair_exposure_identity g e δ p q
  cases p <;> cases q <;>
    simp_all [merges, splits, reversals, indicator] <;> linarith

/-- Exhaust all 13 monotone paths for a two-letter pair. -/
theorem pair_lower_bound (g e s : ℚ) (hg : 0 ≤ g) (he : 0 ≤ e)
    (hs : 0 ≤ s) (hsmax : s ≤ 2 * (g + e))
    {p : List Move} (hp : p ∈ paths 2 2) :
    s ≤ score g e s 0 0 none p := by
  simp only [paths, List.map_cons, List.map_nil, List.map_append, List.append_assoc,
    List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil,
    or_false] at hp
  rcases hp with hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp
  all_goals subst p
  all_goals simp [score]
  all_goals linarith

theorem family_lower_bound {n : ℕ} (g e s : ℚ) (hg : 0 ≤ g) (he : 0 ≤ e)
    (hs : 0 ≤ s) (hsmax : s ≤ 2 * (g + e))
    (f : PairFamily n) (hf : ValidPairFamily f) :
    s * pairCount n ≤ familyScore g e s f := by
  have h : (∑ _ij ∈ rowPairs n, s) ≤ familyScore g e s f := by
    apply Finset.sum_le_sum
    intro ij hij
    obtain ⟨hl, hr⟩ := hf ij hij
    exact pair_lower_bound g e s hg he hs hsmax (path_in_two_two hl hr)
  simpa [pairCount, nsmul_eq_mul, mul_comm] using h

theorem alignment_lower_bound {n : ℕ} (g e s : ℚ) (hg : 0 ≤ g) (he : 0 ≤ e)
    (hs : 0 ≤ s) (hsmax : s ≤ 2 * (g + e))
    (a : List (Finset (Fin n))) (ha : ValidAlignment a) :
    s * pairCount n ≤ alignmentScore g e s a :=
  family_lower_bound g e s hg he hs hsmax _ (projection_valid ha)

end HistoryPruning
