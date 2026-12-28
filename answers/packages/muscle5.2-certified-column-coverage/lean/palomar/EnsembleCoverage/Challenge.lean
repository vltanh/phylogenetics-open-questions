module

public import Mathlib

@[expose] public section

namespace EnsembleCoverageChallenge

section Defs

open scoped BigOperators Classical

noncomputable section

def uniformAverage {Ω : Type*} [Fintype Ω] (f : Ω → ℚ) : ℚ :=
  (∑ x, f x) / (Fintype.card Ω : ℚ)

def probability {Ω : Type*} [Fintype Ω] (P : Ω → Prop) : ℚ :=
  uniformAverage (fun x => if P x then 1 else 0)

theorem uniformAverage_const {Ω : Type*} [Fintype Ω] [Nonempty Ω]
    (c : ℚ) : uniformAverage (fun _ : Ω => c) = c := by
  sorry

theorem uniformAverage_nonneg {Ω : Type*} [Fintype Ω]
    (f : Ω → ℚ) (hf : ∀ x, 0 ≤ f x) : 0 ≤ uniformAverage f := by
  sorry

theorem uniformAverage_mono {Ω : Type*} [Fintype Ω]
    (f g : Ω → ℚ) (h : ∀ x, f x ≤ g x) :
    uniformAverage f ≤ uniformAverage g := by
  sorry

theorem uniformAverage_add {Ω : Type*} [Fintype Ω]
    (f g : Ω → ℚ) :
    uniformAverage (fun x => f x + g x) =
      uniformAverage f + uniformAverage g := by
  sorry

theorem uniformAverage_sub {Ω : Type*} [Fintype Ω]
    (f g : Ω → ℚ) :
    uniformAverage (fun x => f x - g x) =
      uniformAverage f - uniformAverage g := by
  sorry

theorem probability_nonneg {Ω : Type*} [Fintype Ω] (P : Ω → Prop) :
    0 ≤ probability P := by
  sorry

theorem probability_le_one {Ω : Type*} [Fintype Ω] [Nonempty Ω]
    (P : Ω → Prop) : probability P ≤ 1 := by
  sorry

theorem probability_mono {Ω : Type*} [Fintype Ω]
    (P Q : Ω → Prop) (h : ∀ x, P x → Q x) :
    probability P ≤ probability Q := by
  sorry

theorem probability_compl {Ω : Type*} [Fintype Ω] [Nonempty Ω]
    (P : Ω → Prop) : probability (fun x => ¬ P x) = 1 - probability P := by
  sorry

theorem probability_eq_card {Ω : Type*} [Fintype Ω] (P : Ω → Prop) :
    probability P = ((Finset.univ.filter P).card : ℚ) /
      (Fintype.card Ω : ℚ) := by
  sorry

/-- A uniform function `Fin m → Seed` is exactly an iid, with-replacement seed
batch.  This identity derives its product law by a finite sum of products. -/
theorem iid_average_product {Seed : Type*} [Fintype Seed]
    (m : ℕ) (f : Seed → ℚ) :
    uniformAverage (fun x : Fin m → Seed => ∏ i, f (x i)) =
      (uniformAverage f) ^ m := by
  sorry

theorem iid_probability_all {Seed : Type*} [Fintype Seed]
    (m : ℕ) (P : Seed → Prop) :
    probability (fun x : Fin m → Seed => ∀ i, P (x i)) =
      (probability P) ^ m := by
  sorry

/-- Uniform averaging over a finite product is iterated uniform averaging.
This is the independence bridge used for the complete adaptive sampling tape. -/
theorem uniformAverage_prod {A B : Type*} [Fintype A] [Fintype B]
    (f : A → B → ℚ) :
    uniformAverage (fun x : A × B => f x.1 x.2) =
      uniformAverage (fun a => uniformAverage (fun b => f a b)) := by
  sorry

/-- The uniform law on a tuple of finite seeds is the product of the coordinate
laws.  This is the runtime bridge when each guide stratum receives its own
independently drawn positive integer seed. -/
theorem uniformAverage_tensor {I Seed : Type*} [Fintype I] [Fintype Seed]
    (f : I → Seed → ℚ) :
    uniformAverage (fun x : I → Seed => ∏ i, f i (x i)) =
      ∏ i, uniformAverage (f i) := by
  sorry

theorem uniformAverage_coordinate {I Seed : Type*}
    [Fintype I] [Fintype Seed] [Nonempty Seed] (i : I) (f : Seed → ℚ) :
    uniformAverage (fun x : I → Seed => f (x i)) = uniformAverage f := by
  sorry

theorem coordinate_probability {I Seed : Type*}
    [Fintype I] [Fintype Seed] [Nonempty Seed] (i : I) (P : Seed → Prop) :
    probability (fun x : I → Seed => P (x i)) = probability P := by
  sorry

abbrev Batch (Seed : Type*) (m : ℕ) := Fin m → Seed

variable {Column Seed Stratum : Type*}
  [DecidableEq Column] [Fintype Seed]

def risk (output : Stratum → Seed → Finset Column)
    (seen : Finset Column) (h : Stratum) : ℚ :=
  probability (fun seed => ¬ output h seed ⊆ seen)

def Passes (output : Stratum → Seed → Finset Column)
    (seen : Finset Column) {m : ℕ} (batch : Batch Seed m) : Prop :=
  ∀ i h, output h (batch i) ⊆ seen

def Unsafe (output : Stratum → Seed → Finset Column)
    (seen : Finset Column) (ε : ℚ) : Prop :=
  ∃ h, ε < risk output seen h

theorem risk_nonneg (output : Stratum → Seed → Finset Column)
    (seen : Finset Column) (h : Stratum) : 0 ≤ risk output seen h := by
  sorry

theorem risk_le_one [Nonempty Seed]
    (output : Stratum → Seed → Finset Column)
    (seen : Finset Column) (h : Stratum) : risk output seen h ≤ 1 := by
  sorry

/-- Adding observed columns cannot increase any stratum's missing-column risk. -/
theorem risk_antitone (output : Stratum → Seed → Finset Column)
    (seen more : Finset Column) (hsub : seen ⊆ more) (h : Stratum) :
    risk output more h ≤ risk output seen h := by
  sorry

/-- Independent per-stratum scalar seed draws, as used by the executable,
instantiate the model by a tuple seed without changing any stratum's risk. -/
theorem tuple_seed_risk [Fintype Stratum] [Nonempty Seed]
    (output : Stratum → Seed → Finset Column) (seen : Finset Column)
    (h : Stratum) :
    risk (fun h (seeds : Stratum → Seed) => output h (seeds h)) seen h =
      risk output seen h := by
  sorry

end

end Defs

section Validation

open scoped BigOperators Classical

noncomputable section

variable {Column Seed Stratum : Type*}
  [DecidableEq Column] [Fintype Seed] [Nonempty Seed]

/-- Exact false-pass probability for one guide stratum. -/
theorem zero_discovery_probability
    (output : Stratum → Seed → Finset Column) (seen : Finset Column)
    (h : Stratum) (m : ℕ) :
    probability (fun batch : Batch Seed m =>
      ∀ i, output h (batch i) ⊆ seen) = (1 - risk output seen h) ^ m := by
  sorry

/-- The actual all-stratum pass event also has an exact iid-seed law.  This
uses the union-discovery probability, not independence between guide strata. -/
theorem all_strata_pass_probability
    (output : Stratum → Seed → Finset Column) (seen : Finset Column)
    (m : ℕ) :
    probability (fun batch : Batch Seed m => Passes output seen batch) =
      (1 - probability (fun seed => ∃ h, ¬ output h seed ⊆ seen)) ^ m := by
  sorry

/-- A bad stratum alone bounds the probability that every stratum passes.
There is no multiplicative factor equal to the number of guide strata. -/
theorem passes_le_bad_stratum
    (output : Stratum → Seed → Finset Column) (seen : Finset Column)
    (ε : ℚ) (m : ℕ) (hbad : Unsafe output seen ε) :
    probability (fun batch : Batch Seed m => Passes output seen batch) ≤
      (1 - ε) ^ m := by
  sorry

/-- The single-epoch bad acceptance bound is derived from the actual iid seed
law.  It is not supplied as a calibration assumption. -/
theorem one_epoch_bad_bound
    (output : Stratum → Seed → Finset Column) (seen : Finset Column)
    (ε : ℚ) (hε : ε ≤ 1) (m : ℕ) :
    probability (fun batch : Batch Seed m =>
      Passes output seen batch ∧ Unsafe output seen ε) ≤ (1 - ε) ^ m := by
  sorry

/-- One composite seed generates a complete guide cycle.  Its merged output
contains every literal column from every guide stratum. -/
def mergedOutput [Fintype Stratum]
    (output : Stratum → Seed → Finset Column) : Unit → Seed → Finset Column :=
  fun _ seed => Finset.univ.biUnion (fun h : Stratum => output h seed)

def unionRisk (output : Stratum → Seed → Finset Column)
    (seen : Finset Column) : ℚ :=
  probability (fun seed => ∃ h, ¬ output h seed ⊆ seen)

theorem merged_subset_iff [Fintype Stratum]
    (output : Stratum → Seed → Finset Column) (seen : Finset Column)
    (u : Unit) (seed : Seed) :
    mergedOutput output u seed ⊆ seen ↔ ∀ h, output h seed ⊆ seen := by
  sorry

theorem passes_merged_iff [Fintype Stratum]
    (output : Stratum → Seed → Finset Column) (seen : Finset Column)
    {m : ℕ} (batch : Batch Seed m) :
    Passes (mergedOutput output) seen batch ↔ Passes output seen batch := by
  sorry

theorem risk_merged [Fintype Stratum]
    (output : Stratum → Seed → Finset Column) (seen : Finset Column)
    (u : Unit) : risk (mergedOutput output) seen u = unionRisk output seen := by
  sorry

theorem stratum_risk_le_union
    (output : Stratum → Seed → Finset Column) (seen : Finset Column)
    (h : Stratum) : risk output seen h ≤ unionRisk output seen := by
  sorry

theorem unsafe_merged_iff [Fintype Stratum]
    (output : Stratum → Seed → Finset Column) (seen : Finset Column)
    (ε : ℚ) :
    Unsafe (mergedOutput output) seen ε ↔ ε < unionRisk output seen := by
  sorry

/-- Same pass condition, stronger target: a complete next guide cycle contains
no unseen column with probability at least `1-ε`. -/
theorem one_epoch_union_bad_bound [Fintype Stratum]
    (output : Stratum → Seed → Finset Column) (seen : Finset Column)
    (ε : ℚ) (hε : ε ≤ 1) (m : ℕ) :
    probability (fun batch : Batch Seed m =>
      Passes output seen batch ∧ ε < unionRisk output seen) ≤ (1 - ε) ^ m := by
  sorry

end

end Validation

section Adaptive

open scoped BigOperators Classical

noncomputable section

structure Policy (Column Seed State : Type*) where
  batchSize : ℕ → ℕ
  seen : ℕ → State → Finset Column
  advance : (epoch : ℕ) → State → Batch Seed (batchSize epoch) → State

/-- An independent, with-replacement finite product of all epoch seed batches. -/
def DrawTape (Seed : Type*) (sizes : ℕ → ℕ) : ℕ → ℕ → Type _
  | 0, _ => PUnit
  | fuel + 1, epoch => Batch Seed (sizes epoch) × DrawTape Seed sizes fuel (epoch + 1)

noncomputable instance drawTapeFintype {Seed : Type*} [Fintype Seed]
    (sizes : ℕ → ℕ) (fuel epoch : ℕ) :
    Fintype (DrawTape Seed sizes fuel epoch) := by
  induction fuel generalizing epoch with
  | zero => exact inferInstanceAs (Fintype PUnit)
  | succ fuel ih =>
      letI := ih (epoch + 1)
      exact inferInstanceAs
        (Fintype (Batch Seed (sizes epoch) × DrawTape Seed sizes fuel (epoch + 1)))

instance drawTapeNonempty {Seed : Type*} [Nonempty Seed]
    (sizes : ℕ → ℕ) (fuel epoch : ℕ) :
    Nonempty (DrawTape Seed sizes fuel epoch) := by
  induction fuel generalizing epoch with
  | zero => exact inferInstanceAs (Nonempty PUnit)
  | succ fuel ih =>
      letI := ih (epoch + 1)
      exact inferInstanceAs
        (Nonempty (Batch Seed (sizes epoch) × DrawTape Seed sizes fuel (epoch + 1)))

variable {Column Seed Stratum State : Type*}
  [DecidableEq Column] [Fintype Seed] [Nonempty Seed]

/-- Event that the first acceptance before the deterministic epoch cap is bad.
Exhausting the cap without acceptance is not a certificate and is not an error. -/
def badAcceptanceEvent
    (output : Stratum → Seed → Finset Column) (ε : ℚ)
    (policy : Policy Column Seed State) :
    (fuel epoch : ℕ) → State → DrawTape Seed policy.batchSize fuel epoch → Prop
  | 0, _, _, _ => False
  | fuel + 1, epoch, state, tape =>
      if Passes output (policy.seen epoch state) tape.1 then
        Unsafe output (policy.seen epoch state) ε
      else
        badAcceptanceEvent output ε policy fuel (epoch + 1)
          (policy.advance epoch state tape.1) tape.2

def failureProbability
    (output : Stratum → Seed → Finset Column) (ε : ℚ)
    (policy : Policy Column Seed State) : ℕ → ℕ → State → ℚ
  | 0, _, _ => 0
  | fuel + 1, epoch, state =>
      uniformAverage (fun batch : Batch Seed (policy.batchSize epoch) =>
        if Passes output (policy.seen epoch state) batch then
          if Unsafe output (policy.seen epoch state) ε then 1 else 0
        else
          failureProbability output ε policy fuel (epoch + 1)
            (policy.advance epoch state batch))

/-- The recursive execution law is exactly the probability of the event on the
full independent finite seed tape.  This establishes the adaptive-law bridge. -/
theorem tape_probability_eq_failureProbability
    (output : Stratum → Seed → Finset Column) (ε : ℚ)
    (policy : Policy Column Seed State) (fuel epoch : ℕ) (state : State) :
    probability (badAcceptanceEvent output ε policy fuel epoch state) =
      failureProbability output ε policy fuel epoch state := by
  sorry

def remainingBudget (budget : ℕ → ℚ) : ℕ → ℕ → ℚ
  | 0, _ => 0
  | fuel + 1, epoch => budget epoch + remainingBudget budget fuel (epoch + 1)

theorem remainingBudget_nonneg (budget : ℕ → ℚ)
    (hb : ∀ epoch, 0 ≤ budget epoch) (fuel epoch : ℕ) :
    0 ≤ remainingBudget budget fuel epoch := by
  sorry

/-- A finite adaptive execution obeys the sum of its predetermined epoch
budgets for every initial history and every past-dependent snapshot policy. -/
theorem adaptive_failure_le_budget
    (output : Stratum → Seed → Finset Column) (ε : ℚ) (hε : ε ≤ 1)
    (policy : Policy Column Seed State) (budget : ℕ → ℚ)
    (hb : ∀ epoch, 0 ≤ budget epoch)
    (hsize : ∀ epoch, (1 - ε) ^ policy.batchSize epoch ≤ budget epoch)
    (fuel epoch : ℕ) (state : State) :
    failureProbability output ε policy fuel epoch state ≤
      remainingBudget budget fuel epoch := by
  sorry

/-- The zero-based epoch `j` spends δ/((j+1)(j+2)). -/
def epochBudget (δ : ℚ) (epoch : ℕ) : ℚ :=
  δ / (((epoch : ℚ) + 1) * ((epoch : ℚ) + 2))

theorem epochBudget_nonneg (δ : ℚ) (hδ : 0 ≤ δ) (epoch : ℕ) :
    0 ≤ epochBudget δ epoch := by
  sorry

theorem epochBudget_telescope (δ : ℚ) (epoch : ℕ) :
    epochBudget δ epoch =
      δ / ((epoch : ℚ) + 1) - δ / ((epoch : ℚ) + 2) := by
  sorry

theorem remainingBudget_epochBudget (δ : ℚ) (fuel epoch : ℕ) :
    remainingBudget (epochBudget δ) fuel epoch =
      δ / ((epoch : ℚ) + 1) - δ / ((epoch : ℚ) + fuel + 1) := by
  sorry

theorem remainingBudget_epochBudget_le (δ : ℚ) (hδ : 0 ≤ δ) (fuel : ℕ) :
    remainingBudget (epochBudget δ) fuel 0 ≤ δ := by
  sorry

/-- Main finite-horizon guarantee, stated directly as a probability on the
actual independent seed tape.  It is uniform over all initial histories. -/
theorem adaptive_certificate
    (output : Stratum → Seed → Finset Column) (ε δ : ℚ)
    (hε : ε ≤ 1) (hδ : 0 ≤ δ) (policy : Policy Column Seed State)
    (hsize : ∀ epoch,
      (1 - ε) ^ policy.batchSize epoch ≤ epochBudget δ epoch)
    (maxEpoch : ℕ) (initial : State) :
    probability (badAcceptanceEvent output ε policy maxEpoch 0 initial) ≤ δ := by
  sorry

/-- An arbitrary independent finite random initial history can be averaged out;
training randomness does not have to be deterministic. -/
theorem adaptive_certificate_random_initial
    {Initial : Type*} [Fintype Initial] [Nonempty Initial]
    (output : Stratum → Seed → Finset Column) (ε δ : ℚ)
    (hε : ε ≤ 1) (hδ : 0 ≤ δ) (policy : Policy Column Seed State)
    (hsize : ∀ epoch,
      (1 - ε) ^ policy.batchSize epoch ≤ epochBudget δ epoch)
    (maxEpoch : ℕ) (initial : Initial → State) :
    probability (fun sample : Initial × DrawTape Seed policy.batchSize maxEpoch 0 =>
      badAcceptanceEvent output ε policy maxEpoch 0 (initial sample.1) sample.2) ≤ δ := by
  sorry

/-- First accepted complete guide cycle has union-discovery risk above ε. -/
def badUnionAcceptanceEvent
    (output : Stratum → Seed → Finset Column) (ε : ℚ)
    (policy : Policy Column Seed State) :
    (fuel epoch : ℕ) → State → DrawTape Seed policy.batchSize fuel epoch → Prop
  | 0, _, _, _ => False
  | fuel + 1, epoch, state, tape =>
      if Passes output (policy.seen epoch state) tape.1 then
        ε < unionRisk output (policy.seen epoch state)
      else
        badUnionAcceptanceEvent output ε policy fuel (epoch + 1)
          (policy.advance epoch state tape.1) tape.2

theorem badUnionAcceptanceEvent_eq_merged [Fintype Stratum]
    (output : Stratum → Seed → Finset Column) (ε : ℚ)
    (policy : Policy Column Seed State) (fuel epoch : ℕ) (state : State)
    (tape : DrawTape Seed policy.batchSize fuel epoch) :
    badUnionAcceptanceEvent output ε policy fuel epoch state tape =
      badAcceptanceEvent (mergedOutput output) ε policy fuel epoch state tape := by
  sorry

/-- Strong main certificate: the chance of accepting while a complete next
guide cycle has unseen-column probability above ε is at most δ.  The executable
uses a tuple of independent scalar seeds as the composite seed, so its four
guide runs instantiate this statement directly. -/
theorem adaptive_union_certificate [Fintype Stratum]
    (output : Stratum → Seed → Finset Column) (ε δ : ℚ)
    (hε : ε ≤ 1) (hδ : 0 ≤ δ) (policy : Policy Column Seed State)
    (hsize : ∀ epoch,
      (1 - ε) ^ policy.batchSize epoch ≤ epochBudget δ epoch)
    (maxEpoch : ℕ) (initial : State) :
    probability (badUnionAcceptanceEvent output ε policy maxEpoch 0 initial) ≤ δ := by
  sorry

/-- Joint-cycle calibration also allows an independent finite random training
history before validation begins. -/
theorem adaptive_union_certificate_random_initial [Fintype Stratum]
    {Initial : Type*} [Fintype Initial] [Nonempty Initial]
    (output : Stratum → Seed → Finset Column) (ε δ : ℚ)
    (hε : ε ≤ 1) (hδ : 0 ≤ δ) (policy : Policy Column Seed State)
    (hsize : ∀ epoch,
      (1 - ε) ^ policy.batchSize epoch ≤ epochBudget δ epoch)
    (maxEpoch : ℕ) (initial : Initial → State) :
    probability (fun sample : Initial × DrawTape Seed policy.batchSize maxEpoch 0 =>
      badUnionAcceptanceEvent output ε policy maxEpoch 0 (initial sample.1) sample.2) ≤ δ := by
  sorry

/-- Every positive epoch budget admits a finite zero-discovery batch size. -/
theorem finite_batch_size (ε β : ℚ) (hε : 0 < ε) (hβ : 0 < β) :
    ∃ m : ℕ, (1 - ε) ^ m ≤ β := by
  sorry

end

end Adaptive

section Termination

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
  sorry

theorem output_subset_enlarge (output : Stratum → Seed → Finset Column)
    (seen : Finset Column) {m : ℕ} (batch : Batch Seed m)
    (i : Fin m) (h : Stratum) :
    output h (batch i) ⊆ enlarge output seen batch := by
  sorry

/-- A batch passes precisely when its full update adds nothing. -/
theorem passes_iff_enlarge_eq (output : Stratum → Seed → Finset Column)
    (seen : Finset Column) {m : ℕ} (batch : Batch Seed m) :
    Passes output seen batch ↔ enlarge output seen batch = seen := by
  sorry

/-- Every failed complete batch reveals at least one new literal column. -/
theorem failed_epoch_strict_growth
    (output : Stratum → Seed → Finset Column)
    (seen : Finset Column) {m : ℕ} (batch : Batch Seed m)
    (hf : ¬ Passes output seen batch) :
    seen.card < (enlarge output seen batch).card := by
  sorry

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
  sorry

/-- The stronger joint-guide-cycle certificate for the same concrete update
controller.  A tuple of independent scalar seeds is one composite seed. -/
theorem coverage_policy_union_certificate [Fintype Seed] [Nonempty Seed]
    (output : Stratum → Seed → Finset Column) (ε δ : ℚ)
    (hε : ε ≤ 1) (hδ : 0 ≤ δ) (sizes : ℕ → ℕ)
    (hsize : ∀ epoch, (1 - ε) ^ sizes epoch ≤ epochBudget δ epoch)
    (maxEpoch : ℕ) (initial : Finset Column) :
    probability (badUnionAcceptanceEvent output ε (coveragePolicy output sizes)
      maxEpoch 0 initial) ≤ δ := by
  sorry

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
  sorry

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
  sorry

/-- A column records the original residue position on each input row; position
zero means a gap.  The all-gap vector is excluded.  This type is an ambient
universe; the row-order constraints restrict whole alignments further. -/
abbrev PositionColumn {Row : Type*} (lengths : Row → ℕ) :=
  {positions : (row : Row) → Fin (lengths row + 1) //
    positions ≠ (fun row => (0 : Fin (lengths row + 1)))}

theorem positionColumn_card {Row : Type*} [Fintype Row]
    (lengths : Row → ℕ) :
    Fintype.card (PositionColumn lengths) = (∏ row, (lengths row + 1)) - 1 := by
  sorry

/-- Specialization of the termination bound to literal residue-position columns
of arbitrary finite input sequences, with arbitrary output alignment sets. -/
theorem position_column_termination {Row : Type*} [Fintype Row]
    (lengths : Row → ℕ)
    (output : Stratum → Seed → Finset (PositionColumn lengths))
    (initial : Finset (PositionColumn lengths)) (sizes : ℕ → ℕ)
    (tape : (j : ℕ) → Batch Seed (sizes j)) :
    ∃ j ≤ ((∏ row, (lengths row + 1)) - 1) - initial.card,
      Passes output (coverageEvolution output initial sizes tape j) (tape j) := by
  sorry

end

end Termination

section Counterexample

open scoped BigOperators Classical

noncomputable section

abbrev MatchChoice (L : ℕ) := Fin L × Fin L
abbrev TwoColumn (L : ℕ) := Fin L ⊕ (Fin L ⊕ MatchChoice L)

def leftColumn {L : ℕ} (i : Fin L) : TwoColumn L := Sum.inl i
def rightColumn {L : ℕ} (j : Fin L) : TwoColumn L := Sum.inr (Sum.inl j)
def matchColumn {L : ℕ} (p : MatchChoice L) : TwoColumn L := Sum.inr (Sum.inr p)

/-- A literal alignment is specified by its row-to-column injections, strict
row order, and absence of all-gap columns.  Every residue has the letter A. -/
structure TwoRowAlignment (L : ℕ) where
  width : ℕ
  left : Fin L → Fin width
  right : Fin L → Fin width
  left_strict : StrictMono left
  right_strict : StrictMono right
  covered : ∀ c, (∃ i, left i = c) ∨ (∃ j, right j = c)

def leftPosition {L : ℕ} (p : MatchChoice L) (a : Fin L) : ℕ :=
  if a.val < p.1.val then a.val else p.2.val + a.val

def rightPosition {L : ℕ} (p : MatchChoice L) (b : Fin L) : ℕ :=
  if b.val ≤ p.2.val then p.1.val + b.val else L + b.val - 1

theorem leftPosition_lt {L : ℕ} (p : MatchChoice L) (a : Fin L) :
    leftPosition p a < 2 * L - 1 := by
  have hi := p.1.is_lt
  have hj := p.2.is_lt
  have ha := a.is_lt
  unfold leftPosition
  split_ifs <;> omega

theorem rightPosition_lt {L : ℕ} (p : MatchChoice L) (b : Fin L) :
    rightPosition p b < 2 * L - 1 := by
  have hi := p.1.is_lt
  have hj := p.2.is_lt
  have hb := b.is_lt
  unfold rightPosition
  split_ifs <;> omega

theorem leftPosition_strict {L : ℕ} (p : MatchChoice L) :
    StrictMono (leftPosition p) := by
  intro a b hab
  have hab' : a.val < b.val := hab
  unfold leftPosition
  split_ifs <;> omega

theorem rightPosition_strict {L : ℕ} (p : MatchChoice L) :
    StrictMono (rightPosition p) := by
  intro a b hab
  have hab' : a.val < b.val := hab
  have hi := p.1.is_lt
  have ha := a.is_lt
  have hb := b.is_lt
  unfold rightPosition
  split_ifs <;> omega

/-- The occupied intervals are H^i, V^j, D, H^(L-i-1), V^(L-j-1). -/
theorem positions_cover {L : ℕ} (p : MatchChoice L) (c : ℕ)
    (hc : c < 2 * L - 1) :
    (∃ a, leftPosition p a = c) ∨ (∃ b, rightPosition p b = c) := by
  have hi := p.1.is_lt
  have hj := p.2.is_lt
  by_cases h₁ : c < p.1.val
  · left
    refine ⟨⟨c, by omega⟩, ?_⟩
    simp [leftPosition, h₁]
  · by_cases h₂ : c < p.1.val + p.2.val
    · right
      refine ⟨⟨c - p.1.val, by omega⟩, ?_⟩
      have h : c - p.1.val ≤ p.2.val := by omega
      simp only [rightPosition, h, if_true]
      omega
    · by_cases h₃ : c < L + p.2.val
      · left
        refine ⟨⟨c - p.2.val, by omega⟩, ?_⟩
        have h : ¬ c - p.2.val < p.1.val := by omega
        simp only [leftPosition, h, if_false]
        omega
      · right
        refine ⟨⟨c - L + 1, by omega⟩, ?_⟩
        have h : ¬ c - L + 1 ≤ p.2.val := by omega
        simp only [rightPosition, h, if_false]
        omega

def oneMatchAlignment {L : ℕ} (p : MatchChoice L) : TwoRowAlignment L where
  width := 2 * L - 1
  left a := ⟨leftPosition p a, leftPosition_lt p a⟩
  right b := ⟨rightPosition p b, rightPosition_lt p b⟩
  left_strict := by intro a b h; exact leftPosition_strict p h
  right_strict := by intro a b h; exact rightPosition_strict p h
  covered := by
    intro c
    rcases positions_cover p c.val c.is_lt with ⟨a, ha⟩ | ⟨b, hb⟩
    · exact Or.inl ⟨a, Fin.ext ha⟩
    · exact Or.inr ⟨b, Fin.ext hb⟩

theorem oneMatch_width {L : ℕ} (p : MatchChoice L) :
    (oneMatchAlignment p).width = 2 * L - 1 := by
  sorry

theorem oneMatch_collision {L : ℕ} (p : MatchChoice L) (a b : Fin L) :
    (oneMatchAlignment p).left a = (oneMatchAlignment p).right b ↔
      a = p.1 ∧ b = p.2 := by
  sorry

def columnOccurs {L : ℕ} (A : TwoRowAlignment L) : TwoColumn L → Prop
  | Sum.inl i => ∀ j, A.left i ≠ A.right j
  | Sum.inr (Sum.inl j) => ∀ i, A.left i ≠ A.right j
  | Sum.inr (Sum.inr p) => A.left p.1 = A.right p.2

def alignmentColumns {L : ℕ} (A : TwoRowAlignment L) : Finset (TwoColumn L) :=
  Finset.univ.filter (columnOccurs A)

def oneMatchColumns {L : ℕ} (p : MatchChoice L) : Finset (TwoColumn L) :=
  insert (matchColumn p)
    (((Finset.univ.erase p.1).image leftColumn) ∪
      ((Finset.univ.erase p.2).image rightColumn))

@[simp] theorem left_mem_oneMatch {L : ℕ} (p : MatchChoice L) (i : Fin L) :
    leftColumn i ∈ oneMatchColumns p ↔ i ≠ p.1 := by
  sorry

@[simp] theorem right_mem_oneMatch {L : ℕ} (p : MatchChoice L) (j : Fin L) :
    rightColumn j ∈ oneMatchColumns p ↔ j ≠ p.2 := by
  sorry

@[simp] theorem match_mem_oneMatch {L : ℕ} (p q : MatchChoice L) :
    matchColumn q ∈ oneMatchColumns p ↔ q = p := by
  sorry

/-- The family column set is exactly that of the actual ordered alignment. -/
theorem oneMatch_realized {L : ℕ} (p : MatchChoice L) :
    alignmentColumns (oneMatchAlignment p) = oneMatchColumns p := by
  sorry

theorem oneMatch_card {L : ℕ} (p : MatchChoice L) :
    (oneMatchColumns p).card = 2 * L - 1 := by
  sorry

/-- A member can lose only the other member's two excluded singleton columns
and its own matched column when the second member is substituted. -/
theorem oneMatch_difference_subset {L : ℕ} (p q : MatchChoice L) :
    oneMatchColumns p \ oneMatchColumns q ⊆
      {leftColumn q.1, rightColumn q.2, matchColumn p} := by
  sorry

theorem oneMatch_difference_card {L : ℕ} (p q : MatchChoice L) :
    (oneMatchColumns p \ oneMatchColumns q).card ≤ 3 := by
  sorry

def singletonCountTwo {L : ℕ} (p q : MatchChoice L) : ℕ :=
  (oneMatchColumns p \ oneMatchColumns q).card +
    (oneMatchColumns q \ oneMatchColumns p).card

def reproducedCountTwo {L : ℕ} (p q : MatchChoice L) : ℕ :=
  (oneMatchColumns p ∩ oneMatchColumns q).card

theorem singleton_count_le_six {L : ℕ} (p q : MatchChoice L) :
    singletonCountTwo p q ≤ 6 := by
  sorry

theorem reproduced_count_lower {L : ℕ} (p q : MatchChoice L) :
    2 * L - 4 ≤ reproducedCountTwo p q := by
  sorry

/-- The source's n2 > n1 suggestion fires after any two sampled alignments,
even though the missing-column probability below can be arbitrarily near one. -/
theorem singleton_rule_always_fires {L : ℕ} (hL : 6 ≤ L)
    (p q : MatchChoice L) : singletonCountTwo p q < reproducedCountTwo p q := by
  sorry

def seenOneMatchColumns {L : ℕ} (D : Finset (MatchChoice L)) : Finset (TwoColumn L) :=
  D.biUnion oneMatchColumns

@[simp] theorem match_mem_seen {L : ℕ} (D : Finset (MatchChoice L))
    (p : MatchChoice L) : matchColumn p ∈ seenOneMatchColumns D ↔ p ∈ D := by
  sorry

theorem oneMatch_seen_iff {L : ℕ} (D : Finset (MatchChoice L))
    (p : MatchChoice L) : oneMatchColumns p ⊆ seenOneMatchColumns D ↔ p ∈ D := by
  sorry

theorem oneMatch_columns_injective (L : ℕ) :
    Function.Injective (@oneMatchColumns L) := by
  sorry

theorem matchChoice_card (L : ℕ) : Fintype.card (MatchChoice L) = L ^ 2 := by
  sorry

def oneMatchRisk {L : ℕ} (D : Finset (MatchChoice L)) : ℚ :=
  probability (fun p : MatchChoice L => ¬ oneMatchColumns p ⊆ seenOneMatchColumns D)

/-- This is the same missing-column risk used by the stopping theorem, with
one uniform seed per literal pair choice. -/
theorem oneMatch_risk_is_stratum {L : ℕ} (D : Finset (MatchChoice L))
    (h : Fin 4) :
    risk (fun (_ : Fin 4) p => oneMatchColumns p) (seenOneMatchColumns D) h =
      oneMatchRisk D := by
  sorry

/-- The next seed is uniform on the L^2 literal match choices.  Every unseen
choice introduces its distinctive matched column, and no seen choice is novel. -/
theorem oneMatch_risk_exact {L : ℕ} (hL : 0 < L) (D : Finset (MatchChoice L)) :
    oneMatchRisk D = 1 - (D.card : ℚ) / ((L : ℚ) ^ 2) := by
  sorry

def observedChoices {L t : ℕ} (samples : Fin t → MatchChoice L) :
    Finset (MatchChoice L) := Finset.univ.image samples

theorem observedChoices_card {L t : ℕ} (samples : Fin t → MatchChoice L) :
    (observedChoices samples).card ≤ t := by
  sorry

theorem sample_risk_lower {L t : ℕ} (hL : 0 < L)
    (samples : Fin t → MatchChoice L) :
    1 - (t : ℚ) / ((L : ℚ) ^ 2) ≤ oneMatchRisk (observedChoices samples) := by
  sorry

theorem two_sample_risk_lower {L : ℕ} (hL : 0 < L) (p q : MatchChoice L) :
    1 - (2 : ℚ) / ((L : ℚ) ^ 2) ≤ oneMatchRisk ({p, q} : Finset (MatchChoice L)) := by
  sorry

/-- Every replicate has exactly 2L-1 columns, so this is precisely the proposed
median-column cap, for every possible history and not merely in expectation. -/
theorem median_cap_risk_lower {L : ℕ} (hL : 0 < L)
    (samples : Fin (2 * L - 1) → MatchChoice L) :
    ((L : ℚ) - 1) ^ 2 / ((L : ℚ) ^ 2) ≤
      oneMatchRisk (observedChoices samples) := by
  sorry

theorem median_cap_risk_simple {L : ℕ} (hL : 0 < L)
    (samples : Fin (2 * L - 1) → MatchChoice L) :
    1 - 2 / (L : ℚ) ≤ oneMatchRisk (observedChoices samples) := by
  sorry

/-- There is no distribution-free diversity guarantee for the median cap,
even within actual two-row alignments of nonempty equal-letter strings. -/
theorem median_cap_arbitrarily_bad (ε : ℚ) (hε : 0 < ε) :
    ∃ L : ℕ, 6 ≤ L ∧ ∀ samples : Fin (2 * L - 1) → MatchChoice L,
      1 - ε < oneMatchRisk (observedChoices samples) := by
  sorry

end

end Counterexample

end EnsembleCoverageChallenge
