import IndelACS.Compression

namespace IndelACS

noncomputable section

theorem candidate_count {α : Type*} [DecidableEq α] {x y : List α}
    (a : Anchor x y) (k : ℕ) : (compressedIntervals a k).card ≤ k + 1 := by
  unfold compressedIntervals
  exact (Finset.card_image_le).trans (by simp)

/-- The endpoint sweep has one update per source coordinate. -/
theorem prefixEndpoint_zero (intervals : Finset (ℕ × ℕ)) :
    prefixEndpoint intervals 0 = endpointBucket intervals 0 := by
  simp [prefixEndpoint, endpointBucket]

theorem prefixEndpoint_succ (intervals : Finset (ℕ × ℕ)) (i : ℕ) :
    prefixEndpoint intervals (i + 1) =
      max (prefixEndpoint intervals i) (endpointBucket intervals (i + 1)) := by
  have hf : intervals.filter (fun p => p.1 ≤ i + 1) =
      intervals.filter (fun p => p.1 ≤ i) ∪ intervals.filter (fun p => p.1 = i + 1) := by
    ext p
    by_cases hp : p ∈ intervals
    · simp only [Finset.mem_filter, Finset.mem_union, hp, true_and]
      omega
    · simp [hp]
  unfold prefixEndpoint endpointBucket
  rw [hf, Finset.sup_union]

/-- Taking a prefix maximum of right endpoints gives the exact profile;
natural subtraction automatically discards already-ended intervals. -/
theorem interval_sweep (intervals : Finset (ℕ × ℕ)) (i : ℕ) :
    intervals.sup (fun p => intervalValue p.1 p.2 i) = prefixEndpoint intervals i - i := by
  classical
  induction intervals using Finset.induction with
  | empty => simp [prefixEndpoint]
  | insert p intervals hnot ih =>
      by_cases hp : p.1 ≤ i
      · simp only [Finset.sup_insert, intervalValue, if_pos hp]
        unfold prefixEndpoint
        rw [Finset.filter_insert, if_pos hp, Finset.sup_insert]
        change max (p.2 - i) (intervals.sup (fun q => intervalValue q.1 q.2 i)) =
          max p.2 (prefixEndpoint intervals i) - i
        rw [ih]
        omega
      · simp only [Finset.sup_insert, intervalValue, if_neg hp, zero_max]
        unfold prefixEndpoint
        rw [Finset.filter_insert, if_neg hp]
        exact ih

theorem compressed_sweep {α : Type*} [DecidableEq α] {x y : List α}
    (a : Anchor x y) (k i : ℕ) :
    compressedProfile a k i = prefixEndpoint (compressedIntervals a k) i - i := by
  have h := interval_sweep (compressedIntervals a k) i
  simpa [compressedIntervals, compressedProfile, Finset.sup_image, Function.comp_def] using h

/-- At most 2e+1 diagonals exist at budget e; this is the classical
bounded-edit frontier count, independently of extension lengths. -/
theorem frontier_state_count (k : ℕ) :
    (∑ e ∈ Finset.range (k + 1), (2 * e + 1)) = (k + 1) ^ 2 := by
  induction k with
  | zero => norm_num
  | succ k ih =>
      rw [Finset.sum_range_succ, ih]
      ring

theorem mismatch_anchor_dominated {α : Type*} [DecidableEq α] {x y : List α}
    (a : Anchor x y) {k e f first last : ℕ} {sx sy tx ty : List α}
    (hbudget : e + f ≤ k) (hsx : SuffixOf sx a.beforeX) (hsy : SuffixOf sy a.beforeY)
    (htx : PrefixOf tx a.afterX) (hty : PrefixOf ty a.afterY)
    (hleft : MismatchWithin e sx sy) (hright : MismatchWithin f tx ty)
    (hfirst : first + sx.length = a.beforeX.length)
    (hlast : last = a.beforeX.length + a.word.length + tx.length) :
    ∃ b ≤ k, candidateLeft a b ≤ first ∧ last ≤ candidateRight a k b := by
  exact anchored_dominated ⟨e, f, sx, sy, tx, ty, hbudget,
    hsx, hsy, htx, hty, mismatch_is_edit hleft, mismatch_is_edit hright, hfirst, hlast⟩

end

end IndelACS
