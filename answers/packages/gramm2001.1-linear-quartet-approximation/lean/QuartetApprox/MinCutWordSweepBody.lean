module
public import QuartetApprox.MinCutWordFound
@[expose] public section
namespace QuartetApprox.MinCut.Word
open WordProgram

def sweepSlots : Fin 17 → Fin 21 := Fin.castLE (by decide)
theorem sweepSlots_injective : Function.Injective sweepSlots := by
  intro i j h
  exact Fin.ext (congrArg (fun k : Fin 21 => k.val) h)

def sweepLocal (r : RegisterFile 20) : RegisterFile 16 := fun i => r (sweepSlots i)
def sweepBody := pairProgram.mapRegisters sweepSlots

noncomputable def sweepResult {n : Nat} (c : Flow.Capacity (Fin n))
    (f : Flow.Assignment (Fin n)) (W : Nat) (state : Flow.SearchState (Fin n))
    (x y : Fin n) (r : RegisterFile 20) : RegisterFile 20 :=
  Function.extend sweepSlots (pairResult c f W state x y (sweepLocal r)) r

theorem sweepResult_low {n : Nat} (c : Flow.Capacity (Fin n))
    (f : Flow.Assignment (Fin n)) (W : Nat) (state : Flow.SearchState (Fin n))
    (x y : Fin n) (r : RegisterFile 20) (j : Fin 17) :
    sweepResult c f W state x y r (sweepSlots j)=
      pairResult c f W state x y (sweepLocal r) j :=
  sweepSlots_injective.extend_apply _ _ _

theorem sweepLocal_result {n : Nat} (c : Flow.Capacity (Fin n))
    (f : Flow.Assignment (Fin n)) (W : Nat) (state : Flow.SearchState (Fin n))
    (x y : Fin n) (r : RegisterFile 20) :
    sweepLocal (sweepResult c f W state x y r)=pairResult c f W state x y (sweepLocal r) := by
  funext i
  exact sweepResult_low c f W state x y r i

theorem sweepResult_high {n : Nat} (c : Flow.Capacity (Fin n))
    (f : Flow.Assignment (Fin n)) (W : Nat) (state : Flow.SearchState (Fin n))
    (x y : Fin n) (r : RegisterFile 20) (j : Fin 21) (hj : 17≤j.val) :
    sweepResult c f W state x y r j=r j := by
  apply Function.extend_apply'
  rintro ⟨i,hi⟩
  have h := congrArg (fun k : Fin 21 => k.val) hi
  have hh := i.isLt
  change i.val=j.val at h
  omega

theorem sweepResult_sources {n : Nat} (c : Flow.Capacity (Fin n))
    (f : Flow.Assignment (Fin n)) (W : Nat) (state : Flow.SearchState (Fin n))
    (x y : Fin n) (r : RegisterFile 20) (j : Fin 6) :
    sweepResult c f W state x y r (Fin.castLE (by decide : 6≤21) j)=
      r (Fin.castLE (by decide : 6≤21) j) := by
  have h := pairResult_sources c f W state x y (sweepLocal r) j
  exact (sweepResult_low c f W state x y r (Fin.castLE (by decide : 6≤17) j)).trans h

theorem runs_sweepBody {n : Nat} (c : Flow.Capacity (Fin n))
    (f : Flow.Assignment (Fin n)) (W : Nat) (capacityBound : ∀ x y,c x y≤W)
    (skew : ∀ x y,f x y= -f y x) (bound : ∀ x y,f x y≤(c x y : Int))
    (state : Flow.SearchState (Fin n)) (x y : Fin n) (r : RegisterFile 20)
    (S : Nat) (size : ∀ i,(r i).length≤S) (big : 2*W≤S)
    (hcap : r 0=capacityArray c) (hflow : r 1=flowArray W f)
    (hstate : r 2=stateArray state) (hx : r 3=nodeWord x) (hy : r 4=nodeWord y)
    (hW : r 5=List.replicate W true) :
    sweepBody.Runs (400*(S+1)) r (fun out => out=sweepResult c f W state x y r) := by
  have hr := runs_pair c f W capacityBound skew bound state x y (sweepLocal r) S
    (fun i => size _) big hcap hflow hstate hx hy hW
  obtain ⟨final,he,hfinal⟩ := hr
  have hm := eval_mapRegisters pairProgram sweepSlots sweepSlots_injective r
    (400*(S+1)) ⟨pairProgram.start,sweepLocal r⟩
  rw [he,Option.map_some] at hm
  have hi : Function.extend sweepSlots (sweepLocal r) r=r := by
    funext j
    by_cases hj : ∃ i,sweepSlots i=j
    · obtain ⟨i,rfl⟩ := hj
      exact sweepSlots_injective.extend_apply _ _ _
    · exact Function.extend_apply' _ _ _ hj
  refine ⟨final.mapRegisters sweepSlots r,?_,?_⟩
  · simpa only [sweepBody,WordConfig.mapRegisters,hi,WordProgram.mapRegisters] using hm
  · simpa only [WordConfig.mapRegisters,hfinal,sweepResult]

theorem sweepResult_size {n : Nat} (c : Flow.Capacity (Fin n))
    (f : Flow.Assignment (Fin n)) (W : Nat) (capacityBound : ∀ x y,c x y≤W)
    (skew : ∀ x y,f x y= -f y x) (bound : ∀ x y,f x y≤(c x y : Int))
    (state : Flow.SearchState (Fin n)) (x y : Fin n) (r : RegisterFile 20)
    (S : Nat) (size : ∀ i,(r i).length≤S) (big : 2*W≤S) (positive : 1≤S)
    (hcap : r 0=capacityArray c) (hflow : r 1=flowArray W f)
    (hstate : r 2=stateArray state) (hW : r 5=List.replicate W true) :
    ∀ i,(sweepResult c f W state x y r i).length≤S := by
  have small := pairResult_size c f W capacityBound skew bound state x y (sweepLocal r)
    S (fun i => size _) big positive hcap hflow hstate hW
  intro j
  by_cases hj : j.val<17
  · let i : Fin 17 := ⟨j.val,hj⟩
    have hi : sweepSlots i=j := Fin.ext rfl
    rw [← hi,sweepResult_low]
    exact small i
  · rw [sweepResult_high c f W state x y r j (by omega)]
    exact size j

theorem sweepResult_found {n : Nat} (c : Flow.Capacity (Fin n))
    (f : Flow.Assignment (Fin n)) (W : Nat) (capacityBound : ∀ x y,c x y≤W)
    (skew : ∀ x y,f x y= -f y x) (bound : ∀ x y,f x y≤(c x y : Int))
    (s : Fin n) (state : Flow.SearchState (Fin n)) (good : Flow.GoodSearch c f s state)
    (x y : Fin n) (old : Option (Fin n × Fin n)) (r : RegisterFile 20)
    (found : FoundCode old (sweepLocal r)) (hx : r 3=nodeWord x) (hy : r 4=nodeWord y) :
    FoundCode (considerPair (Flow.eligible c f state) old (x,y))
      (sweepLocal (sweepResult c f W state x y r)) := by
  rw [sweepLocal_result]
  exact pairResult_found c f W capacityBound skew bound s state good x y old (sweepLocal r)
    found hx hy

end QuartetApprox.MinCut.Word
