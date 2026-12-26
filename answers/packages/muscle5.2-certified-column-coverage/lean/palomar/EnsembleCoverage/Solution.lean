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
  classical
  have hc : (Fintype.card Ω : ℚ) ≠ 0 := by
    exact_mod_cast (Fintype.card_ne_zero (α := Ω))
  simp only [uniformAverage, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [mul_comm, mul_div_cancel_right₀ _ hc]

theorem uniformAverage_nonneg {Ω : Type*} [Fintype Ω]
    (f : Ω → ℚ) (hf : ∀ x, 0 ≤ f x) : 0 ≤ uniformAverage f := by
  exact div_nonneg (Finset.sum_nonneg (fun x _ => hf x)) (Nat.cast_nonneg _)

theorem uniformAverage_mono {Ω : Type*} [Fintype Ω]
    (f g : Ω → ℚ) (h : ∀ x, f x ≤ g x) :
    uniformAverage f ≤ uniformAverage g := by
  exact div_le_div_of_nonneg_right
    (Finset.sum_le_sum (fun x _ => h x)) (Nat.cast_nonneg _)

theorem uniformAverage_add {Ω : Type*} [Fintype Ω]
    (f g : Ω → ℚ) :
    uniformAverage (fun x => f x + g x) =
      uniformAverage f + uniformAverage g := by
  simp only [uniformAverage, Finset.sum_add_distrib, add_div]

theorem uniformAverage_sub {Ω : Type*} [Fintype Ω]
    (f g : Ω → ℚ) :
    uniformAverage (fun x => f x - g x) =
      uniformAverage f - uniformAverage g := by
  simp only [uniformAverage, Finset.sum_sub_distrib, sub_div]

theorem probability_nonneg {Ω : Type*} [Fintype Ω] (P : Ω → Prop) :
    0 ≤ probability P := by
  apply uniformAverage_nonneg
  intro x
  split_ifs <;> norm_num

theorem probability_le_one {Ω : Type*} [Fintype Ω] [Nonempty Ω]
    (P : Ω → Prop) : probability P ≤ 1 := by
  calc
    probability P ≤ uniformAverage (fun _ : Ω => (1 : ℚ)) := by
      apply uniformAverage_mono
      intro x
      split_ifs <;> norm_num
    _ = 1 := uniformAverage_const 1

theorem probability_mono {Ω : Type*} [Fintype Ω]
    (P Q : Ω → Prop) (h : ∀ x, P x → Q x) :
    probability P ≤ probability Q := by
  apply uniformAverage_mono
  intro x
  by_cases hp : P x
  · simp [hp, h x hp]
  · by_cases hq : Q x <;> simp [hp, hq]

theorem probability_compl {Ω : Type*} [Fintype Ω] [Nonempty Ω]
    (P : Ω → Prop) : probability (fun x => ¬ P x) = 1 - probability P := by
  unfold probability
  calc
    _ = uniformAverage (fun x : Ω => 1 - (if P x then 1 else 0 : ℚ)) := by
      apply congrArg uniformAverage
      funext x
      by_cases h : P x <;> simp [h]
    _ = _ := by rw [uniformAverage_sub, uniformAverage_const]

theorem probability_eq_card {Ω : Type*} [Fintype Ω] (P : Ω → Prop) :
    probability P = ((Finset.univ.filter P).card : ℚ) /
      (Fintype.card Ω : ℚ) := by
  classical
  simp [probability, uniformAverage]

/-- A uniform function `Fin m → Seed` is exactly an iid, with-replacement seed
batch.  This identity derives its product law by a finite sum of products. -/
theorem iid_average_product {Seed : Type*} [Fintype Seed]
    (m : ℕ) (f : Seed → ℚ) :
    uniformAverage (fun x : Fin m → Seed => ∏ i, f (x i)) =
      (uniformAverage f) ^ m := by
  classical
  simp only [uniformAverage, Fintype.card_fun, Fintype.card_fin, Nat.cast_pow]
  rw [← Fintype.sum_pow, div_pow]

theorem iid_probability_all {Seed : Type*} [Fintype Seed]
    (m : ℕ) (P : Seed → Prop) :
    probability (fun x : Fin m → Seed => ∀ i, P (x i)) =
      (probability P) ^ m := by
  classical
  calc
    _ = uniformAverage (fun x : Fin m → Seed => ∏ i, (if P (x i) then 1 else 0 : ℚ)) := by
      unfold probability
      apply congrArg uniformAverage
      funext x
      by_cases hx : ∀ i, P (x i)
      · simp [hx]
      · obtain ⟨i, hi⟩ := not_forall.mp hx
        rw [if_neg hx]
        exact (Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])).symm
    _ = _ := iid_average_product m (fun s => if P s then 1 else 0)

/-- Uniform averaging over a finite product is iterated uniform averaging.
This is the independence bridge used for the complete adaptive sampling tape. -/
theorem uniformAverage_prod {A B : Type*} [Fintype A] [Fintype B]
    (f : A → B → ℚ) :
    uniformAverage (fun x : A × B => f x.1 x.2) =
      uniformAverage (fun a => uniformAverage (fun b => f a b)) := by
  classical
  simp only [uniformAverage, Fintype.sum_prod_type, Fintype.card_prod,
    Nat.cast_mul]
  rw [← Finset.sum_div]
  rw [div_div]
  congr 1
  ring

/-- The uniform law on a tuple of finite seeds is the product of the coordinate
laws.  This is the runtime bridge when each guide stratum receives its own
independently drawn positive integer seed. -/
theorem uniformAverage_tensor {I Seed : Type*} [Fintype I] [Fintype Seed]
    (f : I → Seed → ℚ) :
    uniformAverage (fun x : I → Seed => ∏ i, f i (x i)) =
      ∏ i, uniformAverage (f i) := by
  classical
  simp only [uniformAverage, Fintype.card_fun, Nat.cast_pow]
  rw [← Fintype.prod_sum, Finset.prod_div_distrib]
  simp only [Finset.prod_const, Finset.card_univ]

theorem uniformAverage_coordinate {I Seed : Type*}
    [Fintype I] [Fintype Seed] [Nonempty Seed] (i : I) (f : Seed → ℚ) :
    uniformAverage (fun x : I → Seed => f (x i)) = uniformAverage f := by
  classical
  calc
    _ = uniformAverage (fun x : I → Seed =>
        ∏ j, if j = i then f (x j) else 1) := by
      congr 1
      funext x
      exact (Fintype.prod_ite_eq' i (fun j => f (x j))).symm
    _ = ∏ j, uniformAverage (fun s : Seed => if j = i then f s else 1) :=
      uniformAverage_tensor (fun j s => if j = i then f s else 1)
    _ = ∏ j : I, if j = i then uniformAverage f else 1 := by
      apply Finset.prod_congr rfl
      intro j _
      by_cases hj : j = i
      · simp only [hj, if_true]
      · simp only [hj, if_false, uniformAverage_const]
    _ = uniformAverage f :=
      Fintype.prod_ite_eq' i (fun _ => uniformAverage f)

theorem coordinate_probability {I Seed : Type*}
    [Fintype I] [Fintype Seed] [Nonempty Seed] (i : I) (P : Seed → Prop) :
    probability (fun x : I → Seed => P (x i)) = probability P :=
  uniformAverage_coordinate i (fun s => if P s then 1 else 0)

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
    (seen : Finset Column) (h : Stratum) : 0 ≤ risk output seen h :=
  probability_nonneg _

theorem risk_le_one [Nonempty Seed]
    (output : Stratum → Seed → Finset Column)
    (seen : Finset Column) (h : Stratum) : risk output seen h ≤ 1 :=
  probability_le_one _

/-- Adding observed columns cannot increase any stratum's missing-column risk. -/
theorem risk_antitone (output : Stratum → Seed → Finset Column)
    (seen more : Finset Column) (hsub : seen ⊆ more) (h : Stratum) :
    risk output more h ≤ risk output seen h := by
  apply probability_mono
  intro seed hn hs
  exact hn (Finset.Subset.trans hs hsub)

/-- Independent per-stratum scalar seed draws, as used by the executable,
instantiate the model by a tuple seed without changing any stratum's risk. -/
theorem tuple_seed_risk [Fintype Stratum] [Nonempty Seed]
    (output : Stratum → Seed → Finset Column) (seen : Finset Column)
    (h : Stratum) :
    risk (fun h (seeds : Stratum → Seed) => output h (seeds h)) seen h =
      risk output seen h :=
  coordinate_probability h (fun seed => ¬ output h seed ⊆ seen)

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
  rw [iid_probability_all m (fun seed => output h seed ⊆ seen)]
  have hc : probability (fun seed => output h seed ⊆ seen) =
      1 - risk output seen h := by
    simpa only [not_not, risk] using
      probability_compl (fun seed => ¬ output h seed ⊆ seen)
  rw [hc]

/-- The actual all-stratum pass event also has an exact iid-seed law.  This
uses the union-discovery probability, not independence between guide strata. -/
theorem all_strata_pass_probability
    (output : Stratum → Seed → Finset Column) (seen : Finset Column)
    (m : ℕ) :
    probability (fun batch : Batch Seed m => Passes output seen batch) =
      (1 - probability (fun seed => ∃ h, ¬ output h seed ⊆ seen)) ^ m := by
  change probability (fun batch : Batch Seed m =>
    ∀ i, ∀ h, output h (batch i) ⊆ seen) = _
  rw [iid_probability_all m (fun seed => ∀ h, output h seed ⊆ seen)]
  have hc : probability (fun seed => ∀ h, output h seed ⊆ seen) =
      1 - probability (fun seed => ∃ h, ¬ output h seed ⊆ seen) := by
    simpa only [not_exists, not_not] using
      probability_compl (fun seed => ∃ h, ¬ output h seed ⊆ seen)
  rw [hc]

/-- A bad stratum alone bounds the probability that every stratum passes.
There is no multiplicative factor equal to the number of guide strata. -/
theorem passes_le_bad_stratum
    (output : Stratum → Seed → Finset Column) (seen : Finset Column)
    (ε : ℚ) (m : ℕ) (hbad : Unsafe output seen ε) :
    probability (fun batch : Batch Seed m => Passes output seen batch) ≤
      (1 - ε) ^ m := by
  obtain ⟨h, hh⟩ := hbad
  calc
    probability (fun batch : Batch Seed m => Passes output seen batch) ≤
        probability (fun batch : Batch Seed m =>
          ∀ i, output h (batch i) ⊆ seen) := by
      apply probability_mono
      intro batch hb i
      exact hb i h
    _ = (1 - risk output seen h) ^ m :=
      zero_discovery_probability output seen h m
    _ ≤ (1 - ε) ^ m := by
      apply pow_le_pow_left₀ (sub_nonneg.mpr (risk_le_one output seen h))
      linarith

/-- The single-epoch bad acceptance bound is derived from the actual iid seed
law.  It is not supplied as a calibration assumption. -/
theorem one_epoch_bad_bound
    (output : Stratum → Seed → Finset Column) (seen : Finset Column)
    (ε : ℚ) (hε : ε ≤ 1) (m : ℕ) :
    probability (fun batch : Batch Seed m =>
      Passes output seen batch ∧ Unsafe output seen ε) ≤ (1 - ε) ^ m := by
  by_cases hu : Unsafe output seen ε
  · simpa only [hu, and_true] using
      passes_le_bad_stratum output seen ε m hu
  · have hp : probability (fun batch : Batch Seed m =>
        Passes output seen batch ∧ Unsafe output seen ε) = 0 := by
      simp [probability, uniformAverage, hu]
    rw [hp]
    exact pow_nonneg (sub_nonneg.mpr hε) m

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
  constructor
  · intro hs h column hc
    exact hs (Finset.mem_biUnion.mpr ⟨h, Finset.mem_univ h, hc⟩)
  · intro hs column hc
    obtain ⟨h, _, hc⟩ := Finset.mem_biUnion.mp hc
    exact hs h hc

theorem passes_merged_iff [Fintype Stratum]
    (output : Stratum → Seed → Finset Column) (seen : Finset Column)
    {m : ℕ} (batch : Batch Seed m) :
    Passes (mergedOutput output) seen batch ↔ Passes output seen batch := by
  constructor
  · intro hp i h
    exact (merged_subset_iff output seen () (batch i)).mp (hp i ()) h
  · intro hp i u
    exact (merged_subset_iff output seen u (batch i)).mpr (hp i)

theorem risk_merged [Fintype Stratum]
    (output : Stratum → Seed → Finset Column) (seen : Finset Column)
    (u : Unit) : risk (mergedOutput output) seen u = unionRisk output seen := by
  unfold risk unionRisk
  congr 1
  funext seed
  apply propext
  simp only [merged_subset_iff, not_forall]

theorem stratum_risk_le_union
    (output : Stratum → Seed → Finset Column) (seen : Finset Column)
    (h : Stratum) : risk output seen h ≤ unionRisk output seen := by
  apply probability_mono
  intro seed hs
  exact ⟨h, hs⟩

theorem unsafe_merged_iff [Fintype Stratum]
    (output : Stratum → Seed → Finset Column) (seen : Finset Column)
    (ε : ℚ) :
    Unsafe (mergedOutput output) seen ε ↔ ε < unionRisk output seen := by
  constructor
  · rintro ⟨u, hu⟩
    simpa only [risk_merged] using hu
  · intro hu
    refine ⟨(), ?_⟩
    simpa only [risk_merged] using hu

/-- Same pass condition, stronger target: a complete next guide cycle contains
no unseen column with probability at least `1-ε`. -/
theorem one_epoch_union_bad_bound [Fintype Stratum]
    (output : Stratum → Seed → Finset Column) (seen : Finset Column)
    (ε : ℚ) (hε : ε ≤ 1) (m : ℕ) :
    probability (fun batch : Batch Seed m =>
      Passes output seen batch ∧ ε < unionRisk output seen) ≤ (1 - ε) ^ m := by
  simpa only [passes_merged_iff, unsafe_merged_iff] using
    one_epoch_bad_bound (mergedOutput output) seen ε hε m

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
    (oneMatchAlignment p).width = 2 * L - 1 := rfl

theorem oneMatch_collision {L : ℕ} (p : MatchChoice L) (a b : Fin L) :
    (oneMatchAlignment p).left a = (oneMatchAlignment p).right b ↔
      a = p.1 ∧ b = p.2 := by
  change (⟨leftPosition p a, leftPosition_lt p a⟩ : Fin (2 * L - 1)) =
    ⟨rightPosition p b, rightPosition_lt p b⟩ ↔ _
  rw [Fin.mk.injEq]
  have hi := p.1.is_lt
  have hj := p.2.is_lt
  have ha := a.is_lt
  have hb := b.is_lt
  have heqa : a = p.1 ↔ a.val = p.1.val := Fin.ext_iff
  have heqb : b = p.2 ↔ b.val = p.2.val := Fin.ext_iff
  rw [heqa, heqb]
  unfold leftPosition rightPosition
  split_ifs <;> omega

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
  simp [oneMatchColumns, leftColumn, rightColumn, matchColumn]

@[simp] theorem right_mem_oneMatch {L : ℕ} (p : MatchChoice L) (j : Fin L) :
    rightColumn j ∈ oneMatchColumns p ↔ j ≠ p.2 := by
  simp [oneMatchColumns, leftColumn, rightColumn, matchColumn]

@[simp] theorem match_mem_oneMatch {L : ℕ} (p q : MatchChoice L) :
    matchColumn q ∈ oneMatchColumns p ↔ q = p := by
  simp [oneMatchColumns, leftColumn, rightColumn, matchColumn]

/-- The family column set is exactly that of the actual ordered alignment. -/
theorem oneMatch_realized {L : ℕ} (p : MatchChoice L) :
    alignmentColumns (oneMatchAlignment p) = oneMatchColumns p := by
  ext c
  rcases c with i | (j | q)
  · change (leftColumn i ∈ alignmentColumns (oneMatchAlignment p)) ↔ _
    change leftColumn i ∈ alignmentColumns (oneMatchAlignment p) ↔ leftColumn i ∈ oneMatchColumns p
    rw [left_mem_oneMatch]
    simp only [alignmentColumns, Finset.mem_filter, Finset.mem_univ, true_and,
      columnOccurs, leftColumn, ne_eq, oneMatch_collision]
    constructor
    · intro h hi
      exact h p.2 ⟨hi, rfl⟩
    · intro hi j h
      exact hi h.1
  · change (rightColumn j ∈ alignmentColumns (oneMatchAlignment p)) ↔ _
    change rightColumn j ∈ alignmentColumns (oneMatchAlignment p) ↔ rightColumn j ∈ oneMatchColumns p
    rw [right_mem_oneMatch]
    simp only [alignmentColumns, Finset.mem_filter, Finset.mem_univ, true_and,
      columnOccurs, rightColumn, ne_eq, oneMatch_collision]
    constructor
    · intro h hj
      exact h p.1 ⟨rfl, hj⟩
    · intro hj i h
      exact hj h.2
  · change (matchColumn q ∈ alignmentColumns (oneMatchAlignment p)) ↔ _
    change matchColumn q ∈ alignmentColumns (oneMatchAlignment p) ↔ matchColumn q ∈ oneMatchColumns p
    rw [match_mem_oneMatch]
    simp only [alignmentColumns, Finset.mem_filter, Finset.mem_univ, true_and,
      columnOccurs, matchColumn, oneMatch_collision, Prod.ext_iff]

theorem oneMatch_card {L : ℕ} (p : MatchChoice L) :
    (oneMatchColumns p).card = 2 * L - 1 := by
  have hd : Disjoint ((Finset.univ.erase p.1).image leftColumn)
      ((Finset.univ.erase p.2).image rightColumn) := by
    apply Finset.disjoint_left.mpr
    intro c hc hc'
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hc
    obtain ⟨j, _, h⟩ := Finset.mem_image.mp hc'
    simp [leftColumn, rightColumn] at h
  have hn : matchColumn p ∉ ((Finset.univ.erase p.1).image leftColumn) ∪
      ((Finset.univ.erase p.2).image rightColumn) := by
    simp [leftColumn, rightColumn, matchColumn]
  have ha : Function.Injective (@leftColumn L) := by
    intro i j h
    simpa [leftColumn] using h
  have hb : Function.Injective (@rightColumn L) := by
    intro i j h
    simpa [rightColumn] using h
  rw [oneMatchColumns, Finset.card_insert_of_notMem hn,
    Finset.card_union_of_disjoint hd,
    Finset.card_image_of_injective _ ha, Finset.card_image_of_injective _ hb]
  simp only [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
    Fintype.card_fin]
  have hp := p.1.is_lt
  omega

/-- A member can lose only the other member's two excluded singleton columns
and its own matched column when the second member is substituted. -/
theorem oneMatch_difference_subset {L : ℕ} (p q : MatchChoice L) :
    oneMatchColumns p \ oneMatchColumns q ⊆
      {leftColumn q.1, rightColumn q.2, matchColumn p} := by
  intro c hc
  rcases Finset.mem_sdiff.mp hc with ⟨hp, hq⟩
  rcases c with i | (j | r)
  · change leftColumn i ∈ _
    have hi : i = q.1 := by
      change leftColumn i ∉ oneMatchColumns q at hq
      simpa only [left_mem_oneMatch, not_not] using hq
    subst i
    simp
  · change rightColumn j ∈ _
    have hj : j = q.2 := by
      change rightColumn j ∉ oneMatchColumns q at hq
      simpa only [right_mem_oneMatch, not_not] using hq
    subst j
    simp
  · change matchColumn r ∈ _
    have hr : r = p := (match_mem_oneMatch p r).mp hp
    subst r
    simp

theorem oneMatch_difference_card {L : ℕ} (p q : MatchChoice L) :
    (oneMatchColumns p \ oneMatchColumns q).card ≤ 3 := by
  calc
    _ ≤ ({leftColumn q.1, rightColumn q.2, matchColumn p} :
      Finset (TwoColumn L)).card := Finset.card_le_card (oneMatch_difference_subset p q)
    _ = 3 := by simp [leftColumn, rightColumn, matchColumn]

def singletonCountTwo {L : ℕ} (p q : MatchChoice L) : ℕ :=
  (oneMatchColumns p \ oneMatchColumns q).card +
    (oneMatchColumns q \ oneMatchColumns p).card

def reproducedCountTwo {L : ℕ} (p q : MatchChoice L) : ℕ :=
  (oneMatchColumns p ∩ oneMatchColumns q).card

theorem singleton_count_le_six {L : ℕ} (p q : MatchChoice L) :
    singletonCountTwo p q ≤ 6 := by
  have hp := oneMatch_difference_card p q
  have hq := oneMatch_difference_card q p
  unfold singletonCountTwo
  omega

theorem reproduced_count_lower {L : ℕ} (p q : MatchChoice L) :
    2 * L - 4 ≤ reproducedCountTwo p q := by
  have hc := Finset.card_sdiff_add_card_inter (oneMatchColumns p) (oneMatchColumns q)
  rw [oneMatch_card] at hc
  have hd := oneMatch_difference_card p q
  unfold reproducedCountTwo
  omega

/-- The source's n2 > n1 suggestion fires after any two sampled alignments,
even though the missing-column probability below can be arbitrarily near one. -/
theorem singleton_rule_always_fires {L : ℕ} (hL : 6 ≤ L)
    (p q : MatchChoice L) : singletonCountTwo p q < reproducedCountTwo p q := by
  have hs := singleton_count_le_six p q
  have hr := reproduced_count_lower p q
  omega

def seenOneMatchColumns {L : ℕ} (D : Finset (MatchChoice L)) : Finset (TwoColumn L) :=
  D.biUnion oneMatchColumns

@[simp] theorem match_mem_seen {L : ℕ} (D : Finset (MatchChoice L))
    (p : MatchChoice L) : matchColumn p ∈ seenOneMatchColumns D ↔ p ∈ D := by
  simp [seenOneMatchColumns]

theorem oneMatch_seen_iff {L : ℕ} (D : Finset (MatchChoice L))
    (p : MatchChoice L) : oneMatchColumns p ⊆ seenOneMatchColumns D ↔ p ∈ D := by
  constructor
  · intro h
    exact (match_mem_seen D p).mp (h ((match_mem_oneMatch p p).mpr rfl))
  · intro hp c hc
    exact Finset.mem_biUnion.mpr ⟨p, hp, hc⟩

theorem oneMatch_columns_injective (L : ℕ) :
    Function.Injective (@oneMatchColumns L) := by
  intro p q h
  apply (match_mem_oneMatch q p).mp
  rw [← h]
  exact (match_mem_oneMatch p p).mpr rfl

theorem matchChoice_card (L : ℕ) : Fintype.card (MatchChoice L) = L ^ 2 := by
  simp [MatchChoice, pow_two]

def oneMatchRisk {L : ℕ} (D : Finset (MatchChoice L)) : ℚ :=
  probability (fun p : MatchChoice L => ¬ oneMatchColumns p ⊆ seenOneMatchColumns D)

/-- This is the same missing-column risk used by the stopping theorem, with
one uniform seed per literal pair choice. -/
theorem oneMatch_risk_is_stratum {L : ℕ} (D : Finset (MatchChoice L))
    (h : Fin 4) :
    risk (fun (_ : Fin 4) p => oneMatchColumns p) (seenOneMatchColumns D) h =
      oneMatchRisk D := rfl

/-- The next seed is uniform on the L^2 literal match choices.  Every unseen
choice introduces its distinctive matched column, and no seen choice is novel. -/
theorem oneMatch_risk_exact {L : ℕ} (hL : 0 < L) (D : Finset (MatchChoice L)) :
    oneMatchRisk D = 1 - (D.card : ℚ) / ((L : ℚ) ^ 2) := by
  classical
  have hprob : oneMatchRisk D = ((Dᶜ).card : ℚ) / Fintype.card (MatchChoice L) := by
    rw [oneMatchRisk, probability_eq_card]
    apply congrArg (fun n : ℕ => (n : ℚ) / Fintype.card (MatchChoice L))
    apply congrArg Finset.card
    ext p
    simp [oneMatch_seen_iff]
  have hc : D.card ≤ L * L := by
    simpa [MatchChoice, Fintype.card_prod] using Finset.card_le_univ D
  have hq : (L : ℚ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hL)
  rw [hprob, Finset.card_compl]
  simp only [MatchChoice, Fintype.card_prod, Fintype.card_fin]
  rw [Nat.cast_sub hc]
  push_cast
  field_simp [hq]

def observedChoices {L t : ℕ} (samples : Fin t → MatchChoice L) :
    Finset (MatchChoice L) := Finset.univ.image samples

theorem observedChoices_card {L t : ℕ} (samples : Fin t → MatchChoice L) :
    (observedChoices samples).card ≤ t := by
  simpa [observedChoices] using Finset.card_image_le (s := Finset.univ) (f := samples)

theorem sample_risk_lower {L t : ℕ} (hL : 0 < L)
    (samples : Fin t → MatchChoice L) :
    1 - (t : ℚ) / ((L : ℚ) ^ 2) ≤ oneMatchRisk (observedChoices samples) := by
  rw [oneMatch_risk_exact hL]
  have hc : ((observedChoices samples).card : ℚ) ≤ (t : ℚ) := by
    exact_mod_cast observedChoices_card samples
  have hd := div_le_div_of_nonneg_right hc (sq_nonneg (L : ℚ))
  linarith

theorem two_sample_risk_lower {L : ℕ} (hL : 0 < L) (p q : MatchChoice L) :
    1 - (2 : ℚ) / ((L : ℚ) ^ 2) ≤ oneMatchRisk ({p, q} : Finset (MatchChoice L)) := by
  rw [oneMatch_risk_exact hL]
  have hc : ({p, q} : Finset (MatchChoice L)).card ≤ 2 := by
    exact le_trans (Finset.card_insert_le _ _) (by simp)
  have hcq : (({p, q} : Finset (MatchChoice L)).card : ℚ) ≤ 2 := by exact_mod_cast hc
  have hd := div_le_div_of_nonneg_right hcq (sq_nonneg (L : ℚ))
  linarith

/-- Every replicate has exactly 2L-1 columns, so this is precisely the proposed
median-column cap, for every possible history and not merely in expectation. -/
theorem median_cap_risk_lower {L : ℕ} (hL : 0 < L)
    (samples : Fin (2 * L - 1) → MatchChoice L) :
    ((L : ℚ) - 1) ^ 2 / ((L : ℚ) ^ 2) ≤
      oneMatchRisk (observedChoices samples) := by
  have hb := sample_risk_lower hL samples
  have hn : 1 ≤ 2 * L := by omega
  have hq : (L : ℚ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hL)
  have he : (1 : ℚ) - ((2 * L - 1 : ℕ) : ℚ) / ((L : ℚ) ^ 2) =
      ((L : ℚ) - 1) ^ 2 / ((L : ℚ) ^ 2) := by
    rw [Nat.cast_sub hn]
    push_cast
    field_simp [hq]
    ring
  rwa [he] at hb

theorem median_cap_risk_simple {L : ℕ} (hL : 0 < L)
    (samples : Fin (2 * L - 1) → MatchChoice L) :
    1 - 2 / (L : ℚ) ≤ oneMatchRisk (observedChoices samples) := by
  have hb := median_cap_risk_lower hL samples
  have hq : (0 : ℚ) < L := by exact_mod_cast hL
  have he : ((L : ℚ) - 1) ^ 2 / ((L : ℚ) ^ 2) =
      1 - 2 / (L : ℚ) + 1 / ((L : ℚ) ^ 2) := by
    field_simp [ne_of_gt hq]
    ring
  rw [he] at hb
  have hp : (0 : ℚ) ≤ 1 / ((L : ℚ) ^ 2) := by positivity
  linarith

/-- There is no distribution-free diversity guarantee for the median cap,
even within actual two-row alignments of nonempty equal-letter strings. -/
theorem median_cap_arbitrarily_bad (ε : ℚ) (hε : 0 < ε) :
    ∃ L : ℕ, 6 ≤ L ∧ ∀ samples : Fin (2 * L - 1) → MatchChoice L,
      1 - ε < oneMatchRisk (observedChoices samples) := by
  obtain ⟨n, hn⟩ := exists_nat_gt ((2 : ℚ) / ε)
  let L := max 6 n
  have hL : 6 ≤ L := le_max_left _ _
  have hnL : (n : ℚ) ≤ (L : ℚ) := by exact_mod_cast (le_max_right 6 n)
  have hLq : (0 : ℚ) < L := by exact_mod_cast (show 0 < L by omega)
  have hlarge : (2 : ℚ) / ε < L := lt_of_lt_of_le hn hnL
  have hprod : (2 : ℚ) < (L : ℚ) * ε := (div_lt_iff₀ hε).mp hlarge
  have hsmall : (2 : ℚ) / L < ε := (div_lt_iff₀ hLq).mpr (by nlinarith)
  refine ⟨L, hL, ?_⟩
  intro samples
  have hb := median_cap_risk_simple (show 0 < L by omega) samples
  linarith

end

end Counterexample

end EnsembleCoverageChallenge
