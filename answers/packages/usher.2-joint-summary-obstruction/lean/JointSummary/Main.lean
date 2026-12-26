import JointSummary.Recursion
open scoped Classical

namespace JointSummary
open scoped BigOperators

set_option maxRecDepth 100000
set_option maxHeartbeats 800000

/- The four initial histograms enumerate exactly 16 binary characters;
`decide` is ordinary kernel reduction, not `native_decide`. -/
theorem base_stats :
    signedStats combFour 0 = ⟨-1, -1, 2, 2⟩ ∧
    signedStats balancedFour 0 = ⟨-3, -3, 6, 2⟩ ∧
    plainStats combFour 0 = ⟨5, 5, 6, 18⟩ ∧
    plainStats balancedFour 0 = ⟨5, 5, 6, 18⟩ := by decide

theorem plain_equal (k : ℕ) :
    plainStats balancedFour k = plainStats combFour k := by
  induction k with
  | zero => rw [base_stats.2.2.1, base_stats.2.2.2]
  | succ k ih => rw [plainStats_succ, plainStats_succ, ih]

theorem signed_triple (k : ℕ) :
    signedStats balancedFour (k + 1) = triple (signedStats combFour (k + 1)) := by
  induction k with
  | zero => rw [signedStats_succ, signedStats_succ, base_stats.1, base_stats.2.1]; rfl
  | succ k ih =>
      rw [signedStats_succ, signedStats_succ combFour, ih]
      apply Stats.ext <;> simp [signedStep, triple] <;> ring

theorem comb_invariant (k : ℕ) :
    (signedStats combFour k).zero ^ 2 = 1 ∧
    (signedStats combFour k).one ^ 2 = 1 ∧
    (signedStats combFour k).zero + (signedStats combFour k).one +
      (signedStats combFour k).both = 0 ∧
    (signedStats combFour k).cost = (signedStats combFour k).both := by
  induction k with
  | zero => rw [base_stats.1]; norm_num
  | succ k ih =>
      rw [signedStats_succ]
      have hz : (signedStep (signedStats combFour k)).zero =
          -(signedStats combFour k).one := by
        dsimp [signedStep]; linarith [ih.2.2.1]
      have ho : (signedStep (signedStats combFour k)).one =
          (signedStats combFour k).zero := by
        dsimp [signedStep]; linarith [ih.2.2.1]
      constructor
      · rw [hz]; simpa using ih.2.1
      constructor
      · rw [ho]; exact ih.1
      constructor
      · dsimp [signedStep]; ring
      · rfl

theorem contrast_total_zero (k : ℕ) :
    (∑ x : Site (k + 4), contrast k x) = 0 := by
  unfold contrast
  rw [Finset.sum_sub_distrib, (score_sums balancedFour k).1,
    (score_sums combFour k).1, plain_equal]
  ring

theorem contrast_signed (k : ℕ) :
    signedSum (contrast (k + 1)) = -2 * (signedStats combFour (k + 1)).zero := by
  have hB := (score_sums balancedFour (k + 1)).2
  have hC := (score_sums combFour (k + 1)).2
  have hz := (comb_invariant (k + 1)).2.2.1
  have hc := (comb_invariant (k + 1)).2.2.2
  unfold signedSum contrast
  simp_rw [mul_sub]
  rw [Finset.sum_sub_distrib]
  change signedSum (fun x => rootScore (padded balancedFour (k + 1) x)) -
    signedSum (fun x => rootScore (padded combFour (k + 1) x)) = _
  rw [hB, hC, signed_triple]
  dsimp [triple]
  linarith

theorem gap_formula (k : ℕ) :
    evenGap (k + 1) = -(signedStats combFour (k + 1)).zero ∧
    oddGap (k + 1) = (signedStats combFour (k + 1)).zero := by
  have htot := contrast_total_zero (k + 1)
  rw [sum_eq_parity_parts] at htot
  have hdiff := contrast_signed k
  rw [signedSum_eq_difference] at hdiff
  change evenGap (k + 1) + oddGap (k + 1) = 0 at htot
  change evenGap (k + 1) - oddGap (k + 1) = _ at hdiff
  constructor <;> linarith

/-- Main exact obstruction: the two data sets strictly reverse the ranking
of the two explicit fixed-backbone batch topologies, by one score unit. -/
theorem rank_reversal (k : ℕ) :
    evenGap k ^ 2 = 1 ∧ oddGap k = -evenGap k ∧
    evenGap k * oddGap k = -1 := by
  cases k with
  | zero => decide
  | succ k =>
      rcases gap_formula k with ⟨he, ho⟩
      have hunit := (comb_invariant (k + 1)).1
      rw [he, ho]
      constructor
      · simpa using hunit
      constructor
      · ring
      · nlinarith

/-- Any statistic of all proper projections takes the same value on the
two alignments. If it did determine this gap, equality would contradict
rank reversal. The hypothesis names only that summary collision. -/
theorem no_gap_decoder (k : ℕ) {Summary : Type*}
    (summaryEven summaryOdd : Summary) (hs : summaryEven = summaryOdd) :
    ¬∃ decode : Summary → ℤ,
      decode summaryEven = evenGap k ∧ decode summaryOdd = oddGap k := by
  rintro ⟨decode, he, ho⟩
  have hgap : evenGap k = oddGap k := by rw [← he, ← ho, hs]
  have hrev := (rank_reversal k).2.2
  rw [hgap] at hrev
  nlinarith [sq_nonneg (oddGap k)]

/-- The summary collision is proved for the actual full family of
single-deletion pattern histograms; it is not a premise of this theorem. -/
theorem no_summary_decoder (k : ℕ) :
    ¬∃ decode : (Fin (k + 4) → Site (k + 4) → ℤ) → ℤ,
      decode (evenSignature (k + 4)) = evenGap k ∧
      decode (oddSignature (k + 4)) = oddGap k := by
  exact no_gap_decoder k _ _ (signatures_equal (k + 4))

theorem no_summary_rank_decoder (k : ℕ) :
    ¬∃ decode : (Fin (k + 4) → Site (k + 4) → ℤ) → Prop,
      (decode (evenSignature (k + 4)) ↔ evenGap k < 0) ∧
      (decode (oddSignature (k + 4)) ↔ oddGap k < 0) := by
  rintro ⟨decode, he, ho⟩
  rw [signatures_equal] at he
  have hiff : evenGap k < 0 ↔ oddGap k < 0 := he.symm.trans ho
  have hunit := (rank_reversal k).1
  have hopp := (rank_reversal k).2.1
  by_cases hneg : evenGap k < 0
  · have := hiff.mp hneg; linarith
  · have hnonneg : 0 ≤ evenGap k := le_of_not_gt hneg
    have hpos : 0 < evenGap k := by nlinarith
    have hodd : oddGap k < 0 := by linarith
    exact hneg (hiff.mpr hodd)

theorem repeated_rank_reversal (k : ℕ) (m : ℤ) :
    (m * evenGap k) * (m * oddGap k) = -(m ^ 2) := by
  have h := (rank_reversal k).2.2
  calc
    (m * evenGap k) * (m * oddGap k) = m ^ 2 * (evenGap k * oddGap k) := by ring
    _ = -(m ^ 2) := by rw [h]; ring

end JointSummary
