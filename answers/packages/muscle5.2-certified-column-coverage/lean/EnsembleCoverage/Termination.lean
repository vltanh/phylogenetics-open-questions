module

public import EnsembleCoverage.Adaptive


@[expose] public section

/-!
# Deterministic termination of complete validation epochs

Every output of a failed batch is added to the seen set.  Failure therefore
strictly increases its cardinality.  A finite column universe bounds the number
of failed epochs, for every sampling tape, without probabilistic assumptions.

Source-reviewed draft; no compilation or kernel-check claim is made.
-/

namespace EnsembleCoverage

open scoped BigOperators Classical

noncomputable section

variable {Column Seed Stratum : Type*}
  [DecidableEq Column] [Fintype Stratum]

/-- The update used after a complete batch: retain the old set and add every
column observed in every sample and every guide stratum. -/
def enlarge (output : Stratum → Seed → Finset Column)
    (seen : Finset Column) {m : ℕ} (batch : Batch Seed m) : Finset Column :=
  seen ∪ Finset.univ.biUnion (fun i : Fin m =>
    Finset.univ.biUnion (fun h : Stratum => output h (batch i)))

theorem seen_subset_enlarge (output : Stratum → Seed → Finset Column)
    (seen : Finset Column) {m : ℕ} (batch : Batch Seed m) :
    seen ⊆ enlarge output seen batch := by
  exact Finset.subset_union_left

theorem output_subset_enlarge (output : Stratum → Seed → Finset Column)
    (seen : Finset Column) {m : ℕ} (batch : Batch Seed m)
    (i : Fin m) (h : Stratum) :
    output h (batch i) ⊆ enlarge output seen batch := by
  intro column hc
  apply Finset.mem_union.mpr
  right
  exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i,
    Finset.mem_biUnion.mpr ⟨h, Finset.mem_univ h, hc⟩⟩

/-- A batch passes precisely when its full update adds nothing. -/
theorem passes_iff_enlarge_eq (output : Stratum → Seed → Finset Column)
    (seen : Finset Column) {m : ℕ} (batch : Batch Seed m) :
    Passes output seen batch ↔ enlarge output seen batch = seen := by
  constructor
  · intro hp
    apply Finset.Subset.antisymm
    · intro column hc
      rcases Finset.mem_union.mp hc with hc | hc
      · exact hc
      · obtain ⟨i, _, hc⟩ := Finset.mem_biUnion.mp hc
        obtain ⟨h, _, hc⟩ := Finset.mem_biUnion.mp hc
        exact hp i h hc
    · exact seen_subset_enlarge output seen batch
  · intro he i h column hc
    have hm := output_subset_enlarge output seen batch i h hc
    simpa only [he] using hm

/-- Every failed complete batch reveals at least one new literal column. -/
theorem failed_epoch_strict_growth
    (output : Stratum → Seed → Finset Column)
    (seen : Finset Column) {m : ℕ} (batch : Batch Seed m)
    (hf : ¬ Passes output seen batch) :
    seen.card < (enlarge output seen batch).card := by
  by_contra hn
  have hle : (enlarge output seen batch).card ≤ seen.card := by omega
  have he := Finset.eq_of_subset_of_card_le
    (seen_subset_enlarge output seen batch) hle
  exact hf ((passes_iff_enlarge_eq output seen batch).mpr he.symm)

/-- The concrete controller history is its seen-column set.  It takes a frozen
snapshot and, after failure, applies exactly `enlarge`. -/
def coveragePolicy (output : Stratum → Seed → Finset Column)
    (sizes : ℕ → ℕ) : Policy Column Seed (Finset Column) where
  batchSize := sizes
  seen _ seen := seen
  advance _ seen batch := enlarge output seen batch

/-- Calibration specialized to the actual finite-set update controller. -/
theorem coverage_policy_certificate [Fintype Seed] [Nonempty Seed]
    (output : Stratum → Seed → Finset Column) (ε δ : ℚ)
    (hε : ε ≤ 1) (hδ : 0 ≤ δ) (sizes : ℕ → ℕ)
    (hsize : ∀ epoch, (1 - ε) ^ sizes epoch ≤ epochBudget δ epoch)
    (maxEpoch : ℕ) (initial : Finset Column) :
    probability (badAcceptanceEvent output ε (coveragePolicy output sizes)
      maxEpoch 0 initial) ≤ δ := by
  exact adaptive_certificate output ε δ hε hδ (coveragePolicy output sizes)
    hsize maxEpoch initial

/-- The stronger joint-guide-cycle certificate for the same concrete update
controller.  A tuple of independent scalar seeds is one composite seed. -/
theorem coverage_policy_union_certificate [Fintype Seed] [Nonempty Seed]
    (output : Stratum → Seed → Finset Column) (ε δ : ℚ)
    (hε : ε ≤ 1) (hδ : 0 ≤ δ) (sizes : ℕ → ℕ)
    (hsize : ∀ epoch, (1 - ε) ^ sizes epoch ≤ epochBudget δ epoch)
    (maxEpoch : ℕ) (initial : Finset Column) :
    probability (badUnionAcceptanceEvent output ε (coveragePolicy output sizes)
      maxEpoch 0 initial) ≤ δ := by
  exact adaptive_union_certificate output ε δ hε hδ (coveragePolicy output sizes)
    hsize maxEpoch initial

/-- The seen set after `j` complete epochs.  Batch lengths may vary with the
epoch, as they do under the confidence-spending schedule.  The extension beyond
the first passing epoch is only a convenient total-function description. -/
def coverageEvolution (output : Stratum → Seed → Finset Column)
    (initial : Finset Column) (sizes : ℕ → ℕ)
    (tape : (j : ℕ) → Batch Seed (sizes j)) : ℕ → Finset Column
  | 0 => initial
  | j + 1 => enlarge output
      (coverageEvolution output initial sizes tape j) (tape j)

theorem failed_prefix_card_growth
    (output : Stratum → Seed → Finset Column)
    (initial : Finset Column) (sizes : ℕ → ℕ)
    (tape : (j : ℕ) → Batch Seed (sizes j)) (n : ℕ) :
    (∀ j < n, ¬ Passes output
      (coverageEvolution output initial sizes tape j) (tape j)) →
    initial.card + n ≤ (coverageEvolution output initial sizes tape n).card := by
  induction n with
  | zero =>
      intro _
      simp [coverageEvolution]
  | succ n ih =>
      intro hf
      have hp := ih (fun j hj => hf j (Nat.lt_trans hj (Nat.lt_succ_self n)))
      have hs := failed_epoch_strict_growth output
        (coverageEvolution output initial sizes tape n) (tape n)
        (hf n (Nat.lt_succ_self n))
      change initial.card + (n + 1) ≤
        (enlarge output (coverageEvolution output initial sizes tape n) (tape n)).card
      omega

/-- There are at most `card Column - initial.card` failed epochs.  Therefore a
complete run accepts within one more epoch, for every deterministic seed tape.
The returned index is zero based.  An external resource limit may stop earlier
without a certificate; that is not a passing epoch. -/
theorem complete_tape_terminates [Fintype Column]
    (output : Stratum → Seed → Finset Column)
    (initial : Finset Column) (sizes : ℕ → ℕ)
    (tape : (j : ℕ) → Batch Seed (sizes j)) :
    ∃ j ≤ Fintype.card Column - initial.card,
      Passes output (coverageEvolution output initial sizes tape j) (tape j) := by
  by_contra hn
  have hf : ∀ j < Fintype.card Column - initial.card + 1,
      ¬ Passes output (coverageEvolution output initial sizes tape j) (tape j) := by
    intro j hj hp
    apply hn
    exact ⟨j, by omega, hp⟩
  have hg := failed_prefix_card_growth output initial sizes tape
    (Fintype.card Column - initial.card + 1) hf
  have hi := Finset.card_le_univ initial
  have hu := Finset.card_le_univ
    (coverageEvolution output initial sizes tape
      (Fintype.card Column - initial.card + 1))
  omega

/-- A column records the original residue position on each input row; position
zero means a gap.  The all-gap vector is excluded.  This type is an ambient
universe; the row-order constraints restrict whole alignments further. -/
abbrev PositionColumn {Row : Type*} (lengths : Row → ℕ) :=
  {positions : (row : Row) → Fin (lengths row + 1) //
    positions ≠ (fun row => (0 : Fin (lengths row + 1)))}

theorem positionColumn_card {Row : Type*} [Fintype Row]
    (lengths : Row → ℕ) :
    Fintype.card (PositionColumn lengths) = (∏ row, (lengths row + 1)) - 1 := by
  classical
  unfold PositionColumn
  rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq]
  simp only [Fintype.card_pi, Fintype.card_fin]

/-- Specialization of the termination bound to literal residue-position columns
of arbitrary finite input sequences, with arbitrary output alignment sets. -/
theorem position_column_termination {Row : Type*} [Fintype Row]
    (lengths : Row → ℕ)
    (output : Stratum → Seed → Finset (PositionColumn lengths))
    (initial : Finset (PositionColumn lengths)) (sizes : ℕ → ℕ)
    (tape : (j : ℕ) → Batch Seed (sizes j)) :
    ∃ j ≤ ((∏ row, (lengths row + 1)) - 1) - initial.card,
      Passes output (coverageEvolution output initial sizes tape j) (tape j) := by
  simpa only [positionColumn_card] using
    complete_tape_terminates output initial sizes tape

end

end EnsembleCoverage
