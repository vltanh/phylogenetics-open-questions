module

public import EnsembleCoverage.Validation


@[expose] public section

/-!
# Adaptive frozen-set validation with a finite sampling tape

The history state is arbitrary.  An epoch freezes `seen`, consumes a fresh
uniform seed batch, and either accepts or updates the history.  The complete
sampling tape is a finite product of seed batches.  Its literal event probability
is proved equal to the recursive execution probability before calibration is
derived.  No conditional-test-validity contract is assumed.
-/

namespace EnsembleCoverage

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
  induction fuel generalizing epoch state with
  | zero => simp [badAcceptanceEvent, failureProbability, probability, uniformAverage]
  | succ fuel ih =>
      change uniformAverage (fun tape :
          Batch Seed (policy.batchSize epoch) ×
            DrawTape Seed policy.batchSize fuel (epoch + 1) =>
          if badAcceptanceEvent output ε policy (fuel + 1) epoch state tape
            then 1 else 0) = _
      rw [uniformAverage_prod (fun (batch : Batch Seed (policy.batchSize epoch))
          (rest : DrawTape Seed policy.batchSize fuel (epoch + 1)) =>
        if badAcceptanceEvent output ε policy (fuel + 1) epoch state (batch, rest) then 1 else 0)]
      change uniformAverage (fun batch : Batch Seed (policy.batchSize epoch) =>
          uniformAverage (fun rest : DrawTape Seed policy.batchSize fuel (epoch + 1) =>
            if badAcceptanceEvent output ε policy (fuel + 1) epoch state (batch, rest)
              then 1 else 0)) =
        uniformAverage (fun batch : Batch Seed (policy.batchSize epoch) =>
          if Passes output (policy.seen epoch state) batch then
            if Unsafe output (policy.seen epoch state) ε then 1 else 0
          else failureProbability output ε policy fuel (epoch + 1)
            (policy.advance epoch state batch))
      congr 1
      funext batch
      by_cases hp : Passes output (policy.seen epoch state) batch
      · simp only [badAcceptanceEvent, hp, if_true]
        exact uniformAverage_const _
      · simp only [badAcceptanceEvent, hp, if_false]
        exact ih (epoch + 1) (policy.advance epoch state batch)

def remainingBudget (budget : ℕ → ℚ) : ℕ → ℕ → ℚ
  | 0, _ => 0
  | fuel + 1, epoch => budget epoch + remainingBudget budget fuel (epoch + 1)

theorem remainingBudget_nonneg (budget : ℕ → ℚ)
    (hb : ∀ epoch, 0 ≤ budget epoch) (fuel epoch : ℕ) :
    0 ≤ remainingBudget budget fuel epoch := by
  induction fuel generalizing epoch with
  | zero => exact le_rfl
  | succ fuel ih => exact add_nonneg (hb epoch) (ih (epoch + 1))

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
  induction fuel generalizing epoch state with
  | zero => exact le_rfl
  | succ fuel ih =>
      let tail := remainingBudget budget fuel (epoch + 1)
      have ht : 0 ≤ tail := remainingBudget_nonneg budget hb fuel (epoch + 1)
      calc
        failureProbability output ε policy (fuel + 1) epoch state ≤
            uniformAverage (fun batch : Batch Seed (policy.batchSize epoch) =>
              (if Passes output (policy.seen epoch state) batch ∧
                Unsafe output (policy.seen epoch state) ε then 1 else 0) + tail) := by
          apply uniformAverage_mono
          intro batch
          by_cases hp : Passes output (policy.seen epoch state) batch
          · by_cases hu : Unsafe output (policy.seen epoch state) ε <;>
              simp only [hp, hu, if_true, if_false, and_self, true_and] <;> linarith
          · simp only [hp, if_false, false_and, zero_add]
            exact ih (epoch + 1) (policy.advance epoch state batch)
        _ = probability (fun batch : Batch Seed (policy.batchSize epoch) =>
              Passes output (policy.seen epoch state) batch ∧
                Unsafe output (policy.seen epoch state) ε) + tail := by
          rw [uniformAverage_add, uniformAverage_const]
          apply congrArg (· + tail)
          unfold probability
          apply congrArg uniformAverage
          funext batch
          by_cases h : Passes output (policy.seen epoch state) batch ∧
              Unsafe output (policy.seen epoch state) ε <;> simp [h]
        _ ≤ budget epoch + tail := by
          apply add_le_add_left
          exact (one_epoch_bad_bound output (policy.seen epoch state)
            ε hε (policy.batchSize epoch)).trans (hsize epoch)
        _ = remainingBudget budget (fuel + 1) epoch := rfl

/-- The zero-based epoch `j` spends δ/((j+1)(j+2)). -/
def epochBudget (δ : ℚ) (epoch : ℕ) : ℚ :=
  δ / (((epoch : ℚ) + 1) * ((epoch : ℚ) + 2))

theorem epochBudget_nonneg (δ : ℚ) (hδ : 0 ≤ δ) (epoch : ℕ) :
    0 ≤ epochBudget δ epoch := by
  unfold epochBudget
  positivity

theorem epochBudget_telescope (δ : ℚ) (epoch : ℕ) :
    epochBudget δ epoch =
      δ / ((epoch : ℚ) + 1) - δ / ((epoch : ℚ) + 2) := by
  have h1 : (epoch : ℚ) + 1 ≠ 0 := by positivity
  have h2 : (epoch : ℚ) + 2 ≠ 0 := by positivity
  unfold epochBudget
  field_simp [h1, h2]
  <;> ring

theorem remainingBudget_epochBudget (δ : ℚ) (fuel epoch : ℕ) :
    remainingBudget (epochBudget δ) fuel epoch =
      δ / ((epoch : ℚ) + 1) - δ / ((epoch : ℚ) + fuel + 1) := by
  induction fuel generalizing epoch with
  | zero => simp [remainingBudget]
  | succ fuel ih =>
      have h1 : ((epoch + 1 : ℕ) : ℚ) + 1 = (epoch : ℚ) + 2 := by
        push_cast
        ring
      have h2 : ((epoch + 1 : ℕ) : ℚ) + fuel + 1 =
          (epoch : ℚ) + ((fuel + 1 : ℕ) : ℚ) + 1 := by
        push_cast
        ring
      rw [remainingBudget, epochBudget_telescope, ih, h1, h2]
      ring

theorem remainingBudget_epochBudget_le (δ : ℚ) (hδ : 0 ≤ δ) (fuel : ℕ) :
    remainingBudget (epochBudget δ) fuel 0 ≤ δ := by
  rw [remainingBudget_epochBudget]
  simp only [Nat.cast_zero, zero_add, div_one]
  exact sub_le_self _ (div_nonneg hδ (by positivity))

/-- Main finite-horizon guarantee, stated directly as a probability on the
actual independent seed tape.  It is uniform over all initial histories. -/
theorem adaptive_certificate
    (output : Stratum → Seed → Finset Column) (ε δ : ℚ)
    (hε : ε ≤ 1) (hδ : 0 ≤ δ) (policy : Policy Column Seed State)
    (hsize : ∀ epoch,
      (1 - ε) ^ policy.batchSize epoch ≤ epochBudget δ epoch)
    (maxEpoch : ℕ) (initial : State) :
    probability (badAcceptanceEvent output ε policy maxEpoch 0 initial) ≤ δ := by
  rw [tape_probability_eq_failureProbability]
  exact (adaptive_failure_le_budget output ε hε policy (epochBudget δ)
    (epochBudget_nonneg δ hδ) hsize maxEpoch 0 initial).trans
      (remainingBudget_epochBudget_le δ hδ maxEpoch)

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
  simp only [probability]
  rw [uniformAverage_prod (fun (x : Initial)
      (tape : DrawTape Seed policy.batchSize maxEpoch 0) =>
    if badAcceptanceEvent output ε policy maxEpoch 0 (initial x) tape then 1 else 0)]
  calc
    _ ≤ uniformAverage (fun _ : Initial => δ) := by
      apply uniformAverage_mono
      intro x
      exact adaptive_certificate output ε δ hε hδ policy hsize maxEpoch (initial x)
    _ = δ := uniformAverage_const δ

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
  induction fuel generalizing epoch state with
  | zero => rfl
  | succ fuel ih =>
      simp only [badUnionAcceptanceEvent, badAcceptanceEvent,
        passes_merged_iff, unsafe_merged_iff]
      split_ifs
      · rfl
      · exact ih (epoch + 1) (policy.advance epoch state tape.1) tape.2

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
  calc
    probability (badUnionAcceptanceEvent output ε policy maxEpoch 0 initial) =
        probability (badAcceptanceEvent (mergedOutput output) ε policy maxEpoch 0 initial) := by
      congr 1
      funext tape
      exact badUnionAcceptanceEvent_eq_merged output ε policy maxEpoch 0 initial tape
    _ ≤ δ := adaptive_certificate (mergedOutput output) ε δ hε hδ policy hsize maxEpoch initial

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
  simp only [probability]
  rw [uniformAverage_prod (fun (x : Initial)
      (tape : DrawTape Seed policy.batchSize maxEpoch 0) =>
    if badUnionAcceptanceEvent output ε policy maxEpoch 0 (initial x) tape then 1 else 0)]
  calc
    _ ≤ uniformAverage (fun _ : Initial => δ) := by
      apply uniformAverage_mono
      intro x
      exact adaptive_union_certificate output ε δ hε hδ policy hsize maxEpoch (initial x)
    _ = δ := uniformAverage_const δ

/-- Every positive epoch budget admits a finite zero-discovery batch size. -/
theorem finite_batch_size (ε β : ℚ) (hε : 0 < ε) (hβ : 0 < β) :
    ∃ m : ℕ, (1 - ε) ^ m ≤ β := by
  obtain ⟨m, hm⟩ := exists_pow_lt_of_lt_one hβ (by linarith : 1 - ε < 1)
  exact ⟨m, hm.le⟩

end

end EnsembleCoverage
