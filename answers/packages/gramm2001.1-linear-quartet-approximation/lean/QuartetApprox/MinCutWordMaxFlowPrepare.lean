module
public import QuartetApprox.MinCutWordMaxFlowData
@[expose] public section
namespace QuartetApprox.MinCut.Word.MaxFlow
open WordProgram

/-- Registers0/1/2 are the capacity, offset-flow and path arrays. The saved
inputs are W5, n17 and terminal24; value25 and stopped26 are untouched here. -/
def reachSlots : Fin 24 → Fin 32 := Fin.castLE (by decide)
theorem reachSlots_injective : Function.Injective reachSlots := by
  intro i j h
  exact Fin.ext (congrArg (fun k : Fin 32 => k.val) h)
def pathsSlots : Fin 7 → Fin 32 := ![17,2,6,7,8,9,10]
theorem pathsSlots_injective : Function.Injective pathsSlots := by decide
def lookupSlots : Fin 6 → Fin 32 := ![2,24,6,11,7,8]
theorem lookupSlots_injective : Function.Injective lookupSlots := by decide

def resetPaths := InitializePaths.program.mapRegisters pathsSlots
def search := Reach.program.mapRegisters reachSlots
def lookup := arrayProgram lookupSlots
def prepare := sequence resetPaths (sequence search lookup)
def prepWrites : Finset (Fin 32) := Finset.univ.filter (fun j => j.val<24 ∧ j≠0 ∧ j≠1 ∧ j≠5 ∧ j≠17)

def Prepared {n : Nat} (c : Flow.Capacity (Fin n)) (f : Flow.Assignment (Fin n))
    (s t : Fin n) (S : Nat) (reference out : RegisterFile 31) : Prop :=
  StreamFrame prepWrites out reference ∧ WordBound S out ∧
    out 2=stateArray (Flow.reached (List.finRange n) c f s) ∧
    out 11=stateWord (Flow.reached (List.finRange n) c f s) t ∧ out 14=[]

set_option maxHeartbeats 3000000 in
theorem runs_prepare {n : Nat} (positive : 0<n) (c : Flow.Capacity (Fin n)) (f : Flow.Assignment (Fin n))
    (W S : Nat) (capacityBound : ∀ x y,c x y≤W) (skew : ∀ x y,f x y= -f y x)
    (bound : ∀ x y,f x y≤(c x y : Int)) (t : Fin n) (r : RegisterFile 31)
    (size : WordBound S r) (big : storageBound n W≤S)
    (hcap : r 0=capacityArray c) (hflow : r 1=flowArray W f)
    (hW : r 5=List.replicate W true) (hn : r 17=List.replicate n true)
    (ht : r 24=nodeWord t) (flag : r 14=[]) :
    prepare.Runs (1000*(S+1)^4) r (Prepared c f ⟨0,positive⟩ t S r) := by
  let s : Fin n := ⟨0,positive⟩
  obtain ⟨first,he1,hp⟩ := InitializePaths.program_runs_saved pathsSlots pathsSlots_injective
    n W S positive big r (fun i => size _) (by simpa [pathsSlots] using hn)
  have firstFrame : StreamFrame prepWrites first.registers r := by
    intro j hj
    have outside : ∀ j : Fin 32,j∉prepWrites → j=17 ∨ (¬∃ i,pathsSlots i=j) := by decide
    rcases outside j hj with rfl | hout
    · simpa [pathsSlots] using hp.1
    · exact hp.2.2.2 j hout
  have firstBound : WordBound S first.registers :=
    InitializeRepeat.framed_bound pathsSlots r first.registers S size hp.2.2.1 hp.2.2.2
  have fixed : ∀ j : Fin 32,j∈({0,1,5,17,24} : Finset (Fin 32)) → first.registers j=r j := by
    intro j hj
    have outside : ∀ j : Fin 32,j∈({0,1,5,17,24} : Finset (Fin 32)) → j∉prepWrites := by decide
    exact firstFrame j (outside j hj)
  have firstPaths : first.registers 2=stateArray (Flow.initial s) := by simpa [pathsSlots,s] using hp.2.1
  have localCap : first.registers (reachSlots 0)=capacityArray c := by
    simpa only [show reachSlots 0=(0 : Fin 32) by decide] using (fixed 0 (by decide)).trans hcap
  have localFlow : first.registers (reachSlots 1)=flowArray W f := by
    simpa only [show reachSlots 1=(1 : Fin 32) by decide] using (fixed 1 (by decide)).trans hflow
  have localW : first.registers (reachSlots 5)=List.replicate W true := by
    simpa only [show reachSlots 5=(5 : Fin 32) by decide] using (fixed 5 (by decide)).trans hW
  have localN : first.registers (reachSlots 17)=List.replicate n true := by
    simpa only [show reachSlots 17=(17 : Fin 32) by decide] using (fixed 17 (by decide)).trans hn
  have localPaths : first.registers (reachSlots 2)=stateArray (Flow.initial s) := by
    simpa only [show reachSlots 2=(2 : Fin 32) by decide] using firstPaths
  have localFlag : first.registers (reachSlots 14)=[] := by
    simpa only [show reachSlots 14=(14 : Fin 32) by decide] using (hp.2.2.2 14 (by decide)).trans flag
  obtain ⟨second,he2,hq⟩ := Reach.runs_saved reachSlots reachSlots_injective c f W capacityBound skew bound
    s (Flow.initial s) first.registers S firstBound big localCap localFlow localW localN
    (Flow.initial_good c f s) localPaths localFlag
  have secondFrame : StreamFrame prepWrites second.registers first.registers := by
    intro j hj
    have outside : ∀ j : Fin 32,j∉prepWrites → j∉(streamMutable Reach.writes Reach.loopSlots 23).image reachSlots := by decide
    exact hq.1 j (outside j hj)
  have secondPaths : second.registers 2=stateArray (Flow.reached (List.finRange n) c f s) := by
    simpa only [show reachSlots 2=(2 : Fin 32) by decide,Flow.reached,Fintype.card_fin] using hq.2.2.2.1
  have secondFlag : second.registers 14=[] := by
    simpa only [show reachSlots 14=(14 : Fin 32) by decide] using hq.2.2.2.2
  have secondTerminal : second.registers 24=nodeWord t :=
    (secondFrame 24 (by decide)).trans ((firstFrame 24 (by decide)).trans ht)
  let state := Flow.reached (List.finRange n) c f s
  let data := stateReadAt state t
  have arrayInput : second.registers (lookupSlots 0)=encodeWords (data.before++data.value::data.after) := by
    simpa only [lookupSlots,Matrix.cons_val,data,ArrayReadData.code] using
      secondPaths.trans (stateReadAt_code state t).symm
  have indexInput : second.registers (lookupSlots 1)=List.replicate data.before.length true := by
    simpa only [lookupSlots,Matrix.cons_val,data,stateReadAt_index,nodeWord] using secondTerminal
  have he3 := eval_array_linear lookupSlots lookupSlots_injective data.before data.after data.value
    second.registers S hq.2.1 arrayInput indexInput
  let out := arrayRegisters lookupSlots data.after data.value second.registers
  have lastFrame : StreamFrame prepWrites out second.registers := by
    intro j hj
    have outside : ∀ j : Fin 32,j∉prepWrites → j≠lookupSlots 2 ∧ j≠lookupSlots 3 ∧
      j≠lookupSlots 4 ∧ j≠lookupSlots 5 := by decide
    have h := outside j hj
    exact array_frame lookupSlots lookupSlots_injective _ _ _ j h.1 h.2.1 h.2.2.1 h.2.2.2
  have lastBound : WordBound S out := arrayRegisters_size lookupSlots lookupSlots_injective
    data.before data.after data.value second.registers S hq.2.1 arrayInput
  have lastPaths : out 2=second.registers 2 := array_frame lookupSlots lookupSlots_injective _ _ _ 2
    (by decide) (by decide) (by decide) (by decide)
  have lastValue : out 11=stateWord state t := by
    simpa only [out,show lookupSlots 3=(11 : Fin 32) by decide,data,stateReadAt_value] using
      array_value lookupSlots lookupSlots_injective data.after data.value second.registers
  have hlast := sequence_eval search lookup _ _ _ _ _ he2 he3
  have hall := sequence_eval resetPaths (sequence search lookup) _ _ _ _ _ he1 hlast
  have run : prepare.Runs (50*(S+1)^2+(800*(S+1)^4+33*(S+1)+1)+1) r
      (Prepared c f s t S r) := by
    refine ⟨⟨.second (.second (.second .halt)),out⟩,?_,?_,lastBound,lastPaths.trans secondPaths,lastValue,?_⟩
    · simpa only [prepare,resetPaths,search,lookup,WordProgram.sequence,WordConfig.mapState,out] using hall
    · intro j hj
      exact (lastFrame j hj).trans ((secondFrame j hj).trans (firstFrame j hj))
    · exact (array_frame lookupSlots lookupSlots_injective _ _ _ 14
        (by decide) (by decide) (by decide) (by decide)).trans secondFlag
  apply run.mono
  have one : 1≤(S+1)^2 := Nat.one_le_pow 2 (S+1) (by omega)
  have square : (S+1)^2≤(S+1)^4 := by
    calc
      _ ≤ (S+1)^2*(S+1)^2 := by simpa only [Nat.one_mul] using Nat.mul_le_mul_right ((S+1)^2) one
      _ = _ := by ring
  have linear : S+1≤(S+1)^2 := by nlinarith
  omega

end QuartetApprox.MinCut.Word.MaxFlow
