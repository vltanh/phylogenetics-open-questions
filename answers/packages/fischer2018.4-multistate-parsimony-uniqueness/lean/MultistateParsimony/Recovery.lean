import MultistateParsimony.Small

namespace MultistateParsimony

universe u v w
open Finset
variable {α : Type u} [Fintype α] [DecidableEq α]

/-- The interface uses the actual source-score-two filters and the literal
singleton partition map. Its fiber bound is proved, not a model premise. -/
theorem canonical_interface_exists {S U : SplitSystem α} (s : LocalScores S U) :
    ∃ p : ScoreInterface S U (Finset (Finset α)),
      p.B = sourceBinaryColumns s ∧ p.C = sourceTernaryColumns s ∧
      p.binaryScore = s.targetBinary ∧ p.ternaryScore = s.targetTernary ∧
      p.witnessMap = singletonPartition := by
  refine ⟨{
    B := sourceBinaryColumns s
    C := sourceTernaryColumns s
    binaryScore := s.targetBinary
    ternaryScore := s.targetTernary
    binary_ge_one := ?_
    binary_one_split := ?_
    ternary_ge_two := ?_
    witnessMap := singletonPartition
    witness_mem := ?_
    witness_gain := ?_
    witness_fiber := ?_ }, rfl, rfl, rfl, rfl, rfl⟩
  · intro A hA
    exact s.binary_nonconstant A (mem_filter.mp hA).2
  · intro A hA hscore
    refine mem_sdiff.mpr ⟨(s.target_binary_one A).mp hscore, ?_⟩
    intro hAS
    have hs := (s.source_binary_one A).mpr hAS
    have ht := (mem_filter.mp hA).2
    omega
  · intro P hP
    exact s.ternary_lower P (mem_filter.mp hP).2
  · intro w hw
    apply mem_filter.mpr
    refine ⟨mem_univ _, ?_⟩
    exact (s.source_singleton w (s.valid_witness w hw)).mpr (mem_sdiff.mp hw).1
  · intro w hw
    have hv := s.valid_witness w hw
    have hs := (s.source_singleton w hv).mpr (mem_sdiff.mp hw).1
    have hge := s.ternary_lower (singletonPartition w) hs
    have hne : s.targetTernary (singletonPartition w) ≠ 2 := by
      intro hh
      exact (mem_sdiff.mp hw).2 ((s.target_singleton w hv).mp hh)
    omega
  · intro P hP
    exact singleton_partition_fiber_le_two (witnesses U S) s.valid_witness P

/-- Unified n≥5 representation theorem. The five-taxon premise is the literal
finite certificate after relabelling; all other hypotheses are general. -/
theorem multistate_unique_all {S U : SplitSystem α} {γ : Type w} [DecidableEq γ]
    (p : ScoreInterface S U γ) (r : ℕ) (hr : 3 ≤ r)
    (hS : PairwiseCompatible S) (hn : 5 ≤ Fintype.card α)
    (hi : ∀ A ∈ missing S U, Internal A)
    (hd : 0 < (missing S U).card)
    (hdeck : (deck S).card = (deck U).card)
    (hfive : Fintype.card α = 5 →
      2 * (missing S U).card ≤ (witnesses U S).card) :
    0 < labelledDifference p r := by
  by_cases h6 : 6 ≤ Fintype.card α
  · exact multistate_unique_six p r hr hS h6 hi hd hdeck
  · have hw := hfive (by omega)
    have hb := score_gap_bound p r hr
    have hc : 0 < (r.choose 2 : ℤ) := by
      exact_mod_cast (Nat.choose_pos (by omega : 2 ≤ r))
    have hwz : 2 * ((missing S U).card : ℤ) ≤ (witnesses U S).card := by
      exact_mod_cast hw
    have hdz : (0 : ℤ) < (missing S U).card := by exact_mod_cast hd
    have hrz : (1 : ℤ) ≤ (r : ℤ) - 2 := by omega
    have hinside : 0 < ((r : ℤ) - 2) * (witnesses U S).card -
        (missing S U).card := by
      have hh := mul_le_mul_of_nonneg_right hrz
        (show (0 : ℤ) ≤ (witnesses U S).card by positivity)
      nlinarith
    exact lt_of_lt_of_le (mul_pos hc hinside) hb

/-- The main finite representation theorem, on the actual score-table filters
and canonical singleton map. Every local representation premise is in s. -/
theorem multistate_recovery_local {S U : SplitSystem α}
    (s : LocalScores S U) (r : ℕ) (hr : 3 ≤ r)
    (hS : PairwiseCompatible S) (hn : 5 ≤ Fintype.card α)
    (hi : ∀ A ∈ missing S U, Internal A)
    (hd : 0 < (missing S U).card)
    (hdeck : (deck S).card = (deck U).card)
    (hfive : Fintype.card α = 5 →
      2 * (missing S U).card ≤ (witnesses U S).card) :
    0 < localLabelledDifference s r := by
  obtain ⟨p,hB,hC,hb,hc,hw⟩ := canonical_interface_exists s
  have hp := multistate_unique_all p r hr hS hn hi hd hdeck hfive
  simpa only [labelledDifference,binaryDifference,ternaryDifference,hB,hC,hb,hc,
    localLabelledDifference] using hp

/-- A constant or source-score-one column, with any nonnegative real weight,
cannot lower the competitor-source score difference. -/
theorem low_score_additions_nonnegative {β : Type v} [DecidableEq β]
    (L : Finset β) (weight : β → ℝ) (source target : β → ℕ)
    (hw : ∀ i ∈ L, 0 ≤ weight i)
    (hs : ∀ i ∈ L, source i ≤ 1)
    (ht : ∀ i ∈ L, source i = 1 → 1 ≤ target i) :
    0 ≤ weightedExtensionDifference L weight source target := by
  apply Finset.sum_nonneg
  intro i hi
  apply mul_nonneg (hw i hi)
  have hle : source i ≤ target i := by
    have hsi := hs i hi
    by_cases hzero : source i = 0
    · omega
    · have hone : source i = 1 := by omega
      have hti := ht i hi hone
      omega
  exact sub_nonneg.mpr (by exact_mod_cast hle)

/-- Any positive integer score gap survives the stated weighted low-score
additions. This is the exact abstract statement of the paper's Corollary 5.2. -/
theorem positive_gap_with_additions {β : Type v} [DecidableEq β]
    (D : ℤ) (hD : 0 < D)
    (L : Finset β) (weight : β → ℝ) (source target : β → ℕ)
    (hw : ∀ i ∈ L, 0 ≤ weight i)
    (hs : ∀ i ∈ L, source i ≤ 1)
    (ht : ∀ i ∈ L, source i = 1 → 1 ≤ target i) :
    0 < (D : ℝ) + weightedExtensionDifference L weight source target := by
  have hp : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD
  have ha := low_score_additions_nonnegative L weight source target hw hs ht
  linarith

/-- The unified recovery theorem survives any weighted low-score additions.
The assumptions on the added columns are exactly their elementary score facts. -/
theorem multistate_unique_with_additions {S U : SplitSystem α} {γ : Type w} {β : Type v}
    [DecidableEq γ] [DecidableEq β]
    (p : ScoreInterface S U γ) (r : ℕ) (hr : 3 ≤ r)
    (hS : PairwiseCompatible S) (hn : 5 ≤ Fintype.card α)
    (hi : ∀ A ∈ missing S U, Internal A)
    (hd : 0 < (missing S U).card)
    (hdeck : (deck S).card = (deck U).card)
    (hfive : Fintype.card α = 5 →
      2 * (missing S U).card ≤ (witnesses U S).card)
    (L : Finset β) (weight : β → ℝ) (source target : β → ℕ)
    (hw : ∀ i ∈ L, 0 ≤ weight i)
    (hs : ∀ i ∈ L, source i ≤ 1)
    (ht : ∀ i ∈ L, source i = 1 → 1 ≤ target i) :
    0 < (labelledDifference p r : ℝ) +
      weightedExtensionDifference L weight source target := by
  have hp := multistate_unique_all p r hr hS hn hi hd hdeck hfive
  have hp' : (0 : ℝ) < (labelledDifference p r : ℝ) := by exact_mod_cast hp
  have ha := low_score_additions_nonnegative L weight source target hw hs ht
  linarith

end MultistateParsimony
