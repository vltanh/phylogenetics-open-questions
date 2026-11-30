import FrequencyUniqueness.Boundary

/-! Complete proof-term draft. Kernel and Comparator not run. -/

namespace FrequencyUniquenessChallenge

open FrequencyUniqueness Finset

/-- Lemma 1: every state shore contains a minimal one. -/
theorem minimal_cover {X : Type*} [Fintype X] [DecidableEq X]
    (F : Finset (Finset X)) {A : Finset X} (hA : A ∈ F) :
    ∃ B, IsMinimalShore F B ∧ B ⊆ A := by
  exact FrequencyUniqueness.contains_minimal F hA

/-- Lemma 1: distinct minimal shores are disjoint. -/
theorem disjoint_witnesses {X : Type*} [Fintype X] [DecidableEq X]
    (F : Finset (Finset X)) (hcomp : SplitCompatible F) (hclosed : ComplementClosed F)
    {A B : Finset X} (hA : IsMinimalShore F A) (hB : IsMinimalShore F B)
    (hne : A ≠ B) : Disjoint A B := by
  exact FrequencyUniqueness.minimal_shores_disjoint F hcomp hclosed hA hB hne

/-- Lemma 1: allele-frequency packing bound. -/
theorem witness_budget {X C : Type*} [Fintype X] [DecidableEq X] [Fintype C]
    (H : X → C → Bool) (hH : Compatible H) (s : ℕ) (hbal : Balanced H s) :
    s * (minimalShoreFamily (shores H)).card ≤ Fintype.card X := by
  exact FrequencyUniqueness.matrix_witness_packing H hH s hbal

/-- Theorem 2: classical homozygote criterion, reproved. -/
theorem homozygote_uniqueness {n m : ℕ} (H : Matrix n m) (hH : Compatible H)
    (hh : BothHomozygotes H) : UniquePhase H := by
  exact FrequencyUniqueness.both_homozygotes_unique H hH hh

/-- Corollary 3: minimal-shore certificate. -/
theorem witness_certificate {n m : ℕ} (H : Matrix n m) (hH : Compatible H)
    (hhit : ∀ A ∈ minimalShoreFamily (shores H), Hit A) : UniquePhase H := by
  exact FrequencyUniqueness.witness_certificate_unique H hH hhit

/-- Lemma 4: exact no-internal-pair probability. -/
theorem fixed_shore_probability {n : ℕ} (A : Finset (Copy n)) :
    probability (badShore A) = noHitProbability n A.card := by
  exact FrequencyUniqueness.matching_no_hit_exact A

/-- Lemma 4: exact product formula. -/
theorem fixed_shore_product (n s : ℕ) (hs : s ≤ n) :
    (noHitProbability n s : ℝ) =
      ∏ i ∈ Finset.range s, (1 - (i : ℝ) / (2 * (n : ℝ) - i)) := by
  exact FrequencyUniqueness.no_hit_product n s hs

/-- Lemma 4: exponential envelope. -/
theorem fixed_shore_exponential (n s : ℕ) (hn : 0 < n) :
    (noHitProbability n s : ℝ) ≤
      Real.exp (-((s : ℝ) * ((s : ℝ) - 1) / (2 * (2 * (n : ℝ) - 1)))) := by
  exact FrequencyUniqueness.no_hit_exponential n s hn

/-- Theorem 5: data-dependent failure bound. -/
theorem data_dependent_bound {n m : ℕ} (H : Matrix n m) (hH : Compatible H) :
    probability (badPhase H) ≤
      ∑ A ∈ minimalShoreFamily (shores H), noHitProbability n A.card := by
  exact FrequencyUniqueness.filtered_uniqueness_exact_bound H hH

/-- Theorem 5: uniform frequency-filtered failure bound. -/
theorem uniform_frequency_bound {n m : ℕ} (H : Matrix n m) (hH : Compatible H)
    (s : ℕ) (hs : 0 < s) (hbal : Balanced H s) :
    probability (badPhase H) ≤ ((2 * n / s : ℕ) : ℚ) * noHitProbability n s := by
  exact FrequencyUniqueness.filtered_uniqueness_bound H hH s hs hbal

/-- Corollary 6: m-independent exponential failure bound. -/
theorem exponential_frequency_bound {n m : ℕ} (H : Matrix n m) (hn : 0 < n) (hH : Compatible H)
    (s : ℕ) (hs : 0 < s) (hbal : Balanced H s) :
    (probability (badPhase H) : ℝ) ≤ ((2 * n / s : ℕ) : ℝ) *
      Real.exp (-((s : ℝ) * ((s : ℝ) - 1) / (2 * (2 * (n : ℝ) - 1)))) := by
  exact FrequencyUniqueness.filtered_uniqueness_exponential H hn hH s hs hbal

/-- Proposition 7: paired private mutations force ambiguity. -/
theorem private_mutation_obstruction {n m : ℕ} (H : Matrix n m) (hH : Compatible H)
    (i : Fin n) (c d : Fin m) (hcd : c ≠ d)
    (hc : PrivateAt H c (i, false)) (hd : PrivateAt H d (i, true)) :
    ¬UniquePhase H := by
  exact FrequencyUniqueness.private_pair_ambiguous H hH i c d hcd hc hd

end FrequencyUniquenessChallenge
