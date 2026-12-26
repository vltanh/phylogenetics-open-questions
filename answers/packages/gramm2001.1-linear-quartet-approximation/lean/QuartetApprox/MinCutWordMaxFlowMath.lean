module
public import QuartetApprox.MinCutWordMaxFlowData
@[expose] public section
namespace QuartetApprox.MinCut.Flow
variable {α : Type} [Fintype α] [DecidableEq α]

theorem attempts_step_right (vertices : List α) (c : Capacity α) (s t : α)
    (fuel : Nat) (old : Runtime α) :
    attempt vertices c s t (attempts vertices c s t fuel old)=attempts vertices c s t (fuel+1) old := by
  induction fuel generalizing old with
  | zero => rfl
  | succ fuel ih => exact ih (attempt vertices c s t old)

theorem range_attempts_eq (vertices : List α) (c : Capacity α) (s t : α)
    (n cursor : Nat) (hc : cursor≤n) (old : Runtime α) :
    WordProgram.rangeState n (fun _ state => attempt vertices c s t state) cursor old=
      attempts vertices c s t cursor old := by
  induction cursor with
  | zero => rfl
  | succ cursor ih =>
    rw [WordProgram.rangeState_step n cursor _ old (by omega),ih (by omega)]
    exact attempts_step_right vertices c s t cursor old

def zeroRuntime (α : Type*) : Runtime α := ⟨fun _ _ => 0,0,none⟩

theorem zeroRuntime_valid (c : Capacity α) (s t : α) : (zeroRuntime α).Valid c s t := by
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro x y; simp [zeroRuntime]
  · intro x y; exact Int.natCast_nonneg _
  · intro x hxs hxt; simp [zeroRuntime,balance]
  · simp [zeroRuntime,balance]
  · intro state hstate; cases hstate

/-- The actual W+1-attempt loop terminates with a separating minimum cut and
its exact unary augmentation count; W need only bound the source capacity. -/
theorem attempts_zero_minimum (vertices : List α) (all : ∀ x,x∈vertices)
    (c : Capacity α) (s t : α) (different : s≠t) (W : Nat)
    (sourceBound : ∑ y,c s y≤W) :
    ∃ f value state,attempts vertices c s t (W+1) (zeroRuntime α)=⟨f,value,some state⟩ ∧
      (Runtime.mk f value (some state)).Valid c s t ∧ s∈seen state ∧ t∉seen state ∧
      value=cutCapacity c (seen state) ∧
      ∀ B : Finset α,s∈B → t∉B → cutCapacity c (seen state)≤cutCapacity c B := by
  have valid := zeroRuntime_valid c s t
  have enough : ((∑ y,c s y : Nat) : Int)<balance (fun _ _ : α => 0) s+((W+1 : Nat) : Int) := by
    simp only [balance,Finset.sum_const_zero,Int.zero_add,Nat.cast_add,Nat.cast_one]
    exact Int.lt_add_one_iff.mpr (Int.ofNat_le.mpr sourceBound)
  obtain ⟨g,A,success,hg,hb,hc,hs,ht,hclosed⟩ := unitMaxFlow_spec vertices all c s t different
    (W+1) (fun _ _ => 0) valid.1 valid.2.1 valid.2.2.1 enough
  obtain ⟨value,state,hstate,hA⟩ := attempts_of_success vertices c s t (W+1) _ g A success 0
  have finalValid : (Runtime.mk g value (some state)).Valid c s t := by
    have h := attempts_valid vertices all c s t different (zeroRuntime α) valid (W+1)
    simpa only [zeroRuntime,hstate] using h
  have certificate := finalValid.2.2.2.2 state rfl
  have minimum := residual_closed_minimum c g s t (seen state) finalValid.1 finalValid.2.1
    finalValid.2.2.1 certificate.2.1 certificate.2.2.1 certificate.2.2.2
  refine ⟨g,value,state,hstate,finalValid,certificate.2.1,certificate.2.2.1,?_,minimum.2⟩
  exact Int.ofNat_inj.mp (finalValid.2.2.2.1.symm.trans minimum.1)

end QuartetApprox.MinCut.Flow
