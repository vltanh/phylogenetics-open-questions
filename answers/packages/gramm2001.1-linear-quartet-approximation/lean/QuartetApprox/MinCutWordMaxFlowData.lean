module
public import QuartetApprox.MinCutWordReachSaved
public import QuartetApprox.MinCutWordInitializePaths
public import QuartetApprox.MinCutWordAugmentPath
@[expose] public section
namespace QuartetApprox.MinCut.Flow
variable {α : Type*} [Fintype α] [DecidableEq α]

/-- The stopped state keeps the actual residual-search witnesses, so the
machine can return their source-side cut without a second graph scan. -/
structure Runtime (α : Type*) where
  flow : Assignment α
  value : Nat
  stopped : Option (SearchState α)

def attempt (vertices : List α) (c : Capacity α) (s t : α) (old : Runtime α) : Runtime α :=
  match old.stopped with
  | some _ => old
  | none =>
    let state := reached vertices c old.flow s
    match state t with
    | none => ⟨old.flow,old.value,some state⟩
    | some p => ⟨augment old.flow p,old.value+1,none⟩

def Runtime.Valid (c : Capacity α) (s t : α) (old : Runtime α) : Prop :=
  (∀ x y,old.flow x y= -old.flow y x) ∧
  (∀ x y,old.flow x y≤(c x y : Int)) ∧
  (∀ x,x≠s → x≠t → balance old.flow x=0) ∧
  balance old.flow s=(old.value : Int) ∧
  ∀ state,old.stopped=some state → GoodSearch c old.flow s state ∧
    s∈seen state ∧ t∉seen state ∧
    ∀ x∈seen state,∀ y∉seen state,residual c old.flow x y≤0

theorem Runtime.Valid.value_bound (c : Capacity α) (s t : α) (old : Runtime α)
    (h : old.Valid c s t) (W : Nat) (sourceBound : ∑ y,c s y≤W) : old.value≤W := by
  have bound := value_le_source_capacity c old.flow s h.2.1
  rw [h.2.2.2.1] at bound
  exact (Int.ofNat_le.mp bound).trans sourceBound

theorem attempt_valid (vertices : List α) (all : ∀ x,x∈vertices) (c : Capacity α) (s t : α)
    (different : s≠t) (old : Runtime α) (valid : old.Valid c s t) :
    (attempt vertices c s t old).Valid c s t := by
  cases hs : old.stopped with
  | some state => simpa only [attempt,hs] using valid
  | none =>
    let state := reached vertices c old.flow s
    have good : GoodSearch c old.flow s state := reached_good vertices c old.flow s
    cases ht : state t with
    | none =>
      simp only [attempt,hs,show reached vertices c old.flow s=state from rfl,ht]
      change (Runtime.mk old.flow old.value (some state)).Valid c s t
      refine ⟨valid.1,valid.2.1,valid.2.2.1,valid.2.2.2.1,?_⟩
      intro result hresult
      have eq : state=result := Option.some.inj hresult
      subst result
      refine ⟨good,?_,?_,reached_closed vertices all c old.flow s⟩
      · simp only [seen,Finset.mem_filter,Finset.mem_univ,true_and]
        cases hsource : state s with
        | none => exact False.elim (good.2.2 hsource)
        | some p => rfl
      · simp [seen,ht]
    | some p =>
      have path : ResidualPath c old.flow s t p := good.1 t p ht
      simp only [attempt,hs,show reached vertices c old.flow s=state from rfl,ht]
      change (Runtime.mk (augment old.flow p) (old.value+1) none).Valid c s t
      refine ⟨augment_skew old.flow p valid.1,augment_bound c old.flow s t p valid.2.1 path,
        augment_conservation c old.flow s t p path valid.2.2.1,?_,?_⟩
      · rw [augment_value c old.flow s t p path different,valid.2.2.2.1]
        simp
      · intro result hresult
        cases hresult

def attempts (vertices : List α) (c : Capacity α) (s t : α) : Nat → Runtime α → Runtime α
  | 0,old => old
  | fuel+1,old => attempts vertices c s t fuel (attempt vertices c s t old)

theorem attempts_stopped (vertices : List α) (c : Capacity α) (s t : α) (old : Runtime α)
    (state : SearchState α) (stopped : old.stopped=some state) (fuel : Nat) :
    attempts vertices c s t fuel old=old := by
  induction fuel with
  | zero => rfl
  | succ fuel ih => simpa only [attempts,attempt,stopped] using ih

theorem attempts_valid (vertices : List α) (all : ∀ x,x∈vertices) (c : Capacity α) (s t : α)
    (different : s≠t) (old : Runtime α) (valid : old.Valid c s t) (fuel : Nat) :
    (attempts vertices c s t fuel old).Valid c s t := by
  induction fuel generalizing old with
  | zero => exact valid
  | succ fuel ih => exact ih _ (attempt_valid vertices all c s t different old valid)

/-- The fixed-attempt implementation agrees with the original stopping
algorithm whenever its explicit fuel suffices. Stopped iterations are idle. -/
theorem attempts_of_success (vertices : List α) (c : Capacity α) (s t : α)
    (fuel : Nat) (f : Assignment α) (g : Assignment α) (A : Finset α)
    (success : unitMaxFlow vertices c s t fuel f=some (g,A)) (value : Nat) :
    ∃ finalValue state,attempts vertices c s t fuel ⟨f,value,none⟩=⟨g,finalValue,some state⟩ ∧ seen state=A := by
  induction fuel generalizing f value with
  | zero => simp only [unitMaxFlow] at success; cases success
  | succ fuel ih =>
    cases ht : reached vertices c f s t with
    | none =>
      have pair : (f,seen (reached vertices c f s))=(g,A) := by
        simpa only [unitMaxFlow,ht,Option.some.injEq] using success
      have hf : f=g := congrArg Prod.fst pair
      have hA : seen (reached vertices c f s)=A := congrArg Prod.snd pair
      refine ⟨value,reached vertices c f s,?_,hA⟩
      rw [attempts]
      have first : attempt vertices c s t ⟨f,value,none⟩=⟨f,value,some (reached vertices c f s)⟩ := by
        simp only [attempt,ht]
      rw [first,attempts_stopped vertices c s t _ _ rfl fuel,hf]
    | some p =>
      have success' : unitMaxFlow vertices c s t fuel (augment f p)=some (g,A) := by
        simpa only [unitMaxFlow,ht] using success
      obtain ⟨finalValue,state,he,hA⟩ := ih (augment f p) success' (value+1)
      refine ⟨finalValue,state,?_,hA⟩
      simpa only [attempts,attempt,ht] using he

end QuartetApprox.MinCut.Flow
