module
public import QuartetApprox.MinCutWordGlobalSaved
public import QuartetApprox.MinCutWordLocalBounds
public import QuartetApprox.MinCutWordLocalParse
@[expose] public section
namespace QuartetApprox.MinCut.Word.LocalCut
open WordProgram

def parseSlots : Fin 8 → Fin 48 := ![40,41,42,43,44,45,46,47]
theorem parseSlots_injective : Function.Injective parseSlots := by decide
def capacitySlots : Fin 27 → Fin 48 := ![1,2,42,3,4,6,7,8,9,10,11,12,13,14,15,16,41,43,0,18,19,20,21,22,23,24,25]
theorem capacitySlots_injective : Function.Injective capacitySlots := by decide
def globalSlots : Fin 40 → Fin 48 := Fin.castLE (by decide)
theorem globalSlots_injective : Function.Injective globalSlots := by
  intro i j h
  exact Fin.ext (congrArg (fun k : Fin 48 => k.val) h)
def weightSlots : Fin 3 → Fin 48 := ![44,5,26]
def countSlots : Fin 3 → Fin 48 := ![43,17,26]
theorem weightSlots_injective : Function.Injective weightSlots := by decide
theorem countSlots_injective : Function.Injective countSlots := by decide

def parseProgram := LocalParse.program.mapRegisters parseSlots
def capacityProgram := CapacityMatrix.program.mapRegisters capacitySlots
def weightCopy := copyProgram weightSlots
def countCopy := copyProgram countSlots
def fixProgram := sequence weightCopy countCopy
def prefixProgram := sequence parseProgram (sequence capacityProgram fixProgram)
def globalProgram := Global.program.mapRegisters globalSlots
def program := sequence prefixProgram globalProgram

def fixedRegisters (r : RegisterFile 47) := copyRegisters countSlots (copyRegisters weightSlots r)
def fixWrites : Finset (Fin 48) := {5,17,26}

theorem fixed_frame (r : RegisterFile 47) : StreamFrame fixWrites (fixedRegisters r) r := by
  intro j hj
  have outside : ∀ j : Fin 48,j∉fixWrites → j≠countSlots 1 ∧ j≠countSlots 2 ∧ j≠weightSlots 1 ∧ j≠weightSlots 2 := by decide
  have hout := outside j hj
  exact (copyRegisters_frame countSlots _ j hout.1 hout.2.1).trans
    (copyRegisters_frame weightSlots r j hout.2.2.1 hout.2.2.2)

theorem runs_fix (r : RegisterFile 47) (S : Nat) (size : WordBound S r) :
    fixProgram.Runs (25*(S+1)) r (fun out => out=fixedRegisters r ∧ WordBound S out) := by
  let first := copyRegisters weightSlots r
  have he1 := copyProgram_eval weightSlots weightSlots_injective r
  have he2 := copyProgram_eval countSlots countSlots_injective first
  have whole := sequence_eval weightCopy countCopy _ _ _ _ _ he1 he2
  have firstBound := AugmentMatrix.copy_bound weightSlots r S size
  have finalBound := AugmentMatrix.copy_bound countSlots first S firstBound
  let budget := (r (weightSlots 1)).length+(r (weightSlots 2)).length+7*(r (weightSlots 0)).length+10+
    ((first (countSlots 1)).length+(first (countSlots 2)).length+7*(first (countSlots 0)).length+10)+1
  have run : fixProgram.Runs budget r (fun out => out=fixedRegisters r ∧ WordBound S out) := by
    refine ⟨⟨.second (.second (.second .halt)),fixedRegisters r⟩,?_,rfl,finalBound⟩
    simpa only [fixProgram,weightCopy,countCopy,fixedRegisters,budget,first,WordProgram.sequence,WordConfig.mapState] using whole
  apply run.mono
  have h0 := size (weightSlots 0)
  have h1 := size (weightSlots 1)
  have h2 := size (weightSlots 2)
  have h3 : (first (countSlots 0)).length≤S := firstBound (countSlots 0)
  have h4 : (first (countSlots 1)).length≤S := firstBound (countSlots 1)
  have h5 : (first (countSlots 2)).length≤S := firstBound (countSlots 2)
  dsimp only [budget]
  omega

theorem fixed_weight (r : RegisterFile 47) : fixedRegisters r 5=r 44 := by
  simp [fixedRegisters,copyRegisters,weightSlots,countSlots,Function.update]
theorem fixed_count (r : RegisterFile 47) : fixedRegisters r 17=r 43 := by
  simp [fixedRegisters,copyRegisters,weightSlots,countSlots,Function.update]

end QuartetApprox.MinCut.Word.LocalCut
