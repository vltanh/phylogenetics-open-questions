module
public import FastMulRFSCritical.StateLaw
public import FastMulRFSCritical.Automaton

@[expose] public noncomputable section
namespace FastMulRFSCritical

private lemma state_sum (f : SplitState → ℝ) :
    ∑ s, f s = f .empty + f .failure + f (.pure true) + f (.pure false) +
      f (.mixed true true) + f (.mixed true false) + f (.mixed false true) +
      f (.mixed false false) := by
  have all : (Finset.univ : Finset SplitState) =
      {.empty, .failure, .pure true, .pure false, .mixed true true, .mixed true false,
        .mixed false true, .mixed false false} := by decide
  simp [all, add_assoc]

private lemma state_expectation {α ι : Type*} [DecidableEq α] [Fintype ι]
    (A B J : Finset α) (p : ι → ℝ) (t : ι → Option (GeneTree α)) (f : SplitState → ℝ) :
    ∑ s, stateMass A B J p t s * f s = ∑ i, p i * f (splitState A B J (t i)) := by
  simp only [stateMass, Finset.sum_mul, ite_mul, zero_mul]
  rw [Finset.sum_comm]
  simp

theorem state_mass_total {α ι : Type*} [DecidableEq α] [Fintype ι] (A B J : Finset α)
    (p : ι → ℝ) (t : ι → Option (GeneTree α)) :
    ∑ s, stateMass A B J p t s = ∑ i, p i := by
  simpa using state_expectation A B J p t (fun _ => 1)

theorem state_convolution {α ι κ : Type*} [DecidableEq α] [Fintype ι] [Fintype κ]
    (A B J : Finset α) (p : ι → ℝ) (q : κ → ℝ)
    (l : ι → Option (GeneTree α)) (r : κ → Option (GeneTree α)) :
    stateMass A B J (fun x : ι × κ => p x.1 * q x.2)
        (fun x => prunedFork (l x.1) (r x.2)) =
      stateConvolution (stateMass A B J p l) (stateMass A B J q r) := by
  funext s
  rw [stateConvolution, state_expectation, stateMass, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro i _
  rw [state_expectation, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  simp [state_merge,mul_ite]

theorem convolution_empty (p q : SplitState → ℝ) :
    stateConvolution p q .empty = p .empty * q .empty := by
  simp [stateConvolution,state_sum,SplitState.merge]

theorem convolution_pure (p q : SplitState → ℝ) (d : Bool) :
    stateConvolution p q .empty + stateConvolution p q (.pure d) =
      (p .empty + p (.pure d)) * (q .empty + q (.pure d)) := by
  cases d <;> simp [stateConvolution,state_sum,SplitState.merge] <;> ring

theorem convolution_flag (p q : SplitState → ℝ) (d : Bool) :
    flagMass (stateConvolution p q) d =
      p (.pure true) * q (.pure false) + p (.pure false) * q (.pure true) +
      flagMass p d * (q .empty + q (.pure (!d))) +
      (p .empty + p (.pure (!d))) * flagMass q d := by
  cases d <;> simp [flagMass,stateConvolution,state_sum,SplitState.merge] <;> ring

theorem convolution_both (p q : SplitState → ℝ) :
    stateConvolution p q (.mixed true true) =
      p (.mixed true true) * q .empty + p .empty * q (.mixed true true) +
      p (.pure true) * q (.pure false) + p (.pure false) * q (.pure true) := by
  simp [stateConvolution,state_sum,SplitState.merge]
  ring

theorem accepted_flags (p : SplitState → ℝ) :
    acceptedMass p = flagMass p true + flagMass p false - p (.mixed true true) := by
  simp [acceptedMass,flagMass,state_sum,SplitState.accepts]
  ring

theorem split_mass_inclusion {α ι : Type*} [DecidableEq α] [Fintype ι]
    (A B : Finset α) (p : ι → ℝ) (t : ι → Option (GeneTree α))
    (separate : Disjoint A B) (ha : 2 ≤ A.card) (hb : 2 ≤ B.card) :
    (∑ J ∈ (A ∪ B).powerset, (-1 : ℝ)^J.card * acceptedMass (stateMass A B J p t)) =
      ∑ i, if ({A,B} : Finset (Finset α)) ∈ ((t i).map GeneTree.splits).getD ∅
        then p i else 0 := by
  simp only [acceptedMass,state_expectation,Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  cases e : t i with
  | none => simp [splitState,SplitState.accepts]
  | some u =>
    have sum := congrArg (fun v : ℝ => p i * v) (split_test_inclusion A B u separate ha hb)
    simp only [Finset.mul_sum,mul_ite,mul_one,mul_zero] at sum
    simpa [mul_ite,mul_comm] using sum

end FastMulRFSCritical
