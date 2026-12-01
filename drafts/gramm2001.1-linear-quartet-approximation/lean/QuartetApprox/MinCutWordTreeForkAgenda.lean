module
public import QuartetApprox.MinCutWordDepthFirst
public import QuartetApprox.MinCutWordStackPush
public import QuartetApprox.MachineWordBits
@[expose] public section
namespace QuartetApprox.MinCut.Word.TreeForkAgenda
open WordProgram

def rightSlots : Fin 3 → Fin 64 := ![53,50,54]
def leftSlots : Fin 3 → Fin 64 := ![52,50,54]
theorem rightSlots_injective : Function.Injective rightSlots := by decide
theorem leftSlots_injective : Function.Injective leftSlots := by decide
def rightProgram := StackPush.program rightSlots
def leftProgram := StackPush.program leftSlots
def pushFork := WordPush.program (48 : Fin 64) false
def program := sequence rightProgram (sequence leftProgram pushFork)

set_option maxHeartbeats 3000000 in
theorem runs_program (L S : Nat) (parent left right : Problem) (tail : List Problem) (acc : List Bool)
    (split : parent.Split left right) (leftWire : left.wire.length≤parent.wire.length)
    (rightWire : right.wire.length≤parent.wire.length) (bounded : Forest.Bounded L (parent::tail))
    (big : LocalStorage.budget L≤S) (r : RegisterFile 63) (size : WordBound S r)
    (leftInput : r 52=left.wire) (rightInput : r 53=right.wire) (code : DepthFirst.Code 50 48 tail acc r)
    (reserve : acc.length+Forest.codeSize (parent::tail)≤S) :
    program.Runs (40*(S+1)) r (fun out => DepthFirst.Code 50 48 (left::right::tail) (false::acc) out ∧ WordBound S out) := by
  have step : Forest.Step parent tail acc (left::right::tail) (false::acc) := .split left right split leftWire rightWire
  have afterBounded := step.bounded L parent tail acc _ _ bounded
  have fullSpace : (Forest.wire (left::right::tail)).length≤S := (Forest.wire_bound L _ afterBounded).trans big
  have rightSpace : (encodeWord right.wire++Forest.wire tail).length≤S := by
    have full : Forest.wire (left::right::tail)=encodeWord left.wire++(encodeWord right.wire++Forest.wire tail) := by
      simp only [Forest.wire,List.map_cons,encodeWords_cons]
    rw [full,List.length_append] at fullSpace
    omega
  obtain ⟨first,he1,c1,a1,w1,firstBound,frame1⟩ := StackPush.runs_program rightSlots rightSlots_injective
    right.wire (Forest.wire tail) r S size rightInput code.1 rightSpace
  have firstAgenda : first.registers 50=Forest.wire (right::tail) := by
    simpa only [show rightSlots 1=(50 : Fin 64) by decide,Forest.wire,List.map_cons,encodeWords_cons] using a1
  have firstLeft : first.registers 52=left.wire := (frame1 52 (by decide)).trans leftInput
  have leftSpace : (encodeWord left.wire++Forest.wire (right::tail)).length≤S := by
    simpa only [Forest.wire,List.map_cons,encodeWords_cons] using fullSpace
  obtain ⟨second,he2,c2,a2,w2,secondBound,frame2⟩ := StackPush.runs_program leftSlots leftSlots_injective
    left.wire (Forest.wire (right::tail)) first.registers S firstBound firstLeft firstAgenda leftSpace
  have secondAgenda : second.registers 50=Forest.wire (left::right::tail) := by
    simpa only [show leftSlots 1=(50 : Fin 64) by decide,Forest.wire,List.map_cons,encodeWords_cons] using a2
  have secondAcc : second.registers 48=acc := (frame2 48 (by decide)).trans ((frame1 48 (by decide)).trans code.2)
  let out := Function.update second.registers (48 : Fin 64) (false::second.registers 48)
  have he3 := WordPush.eval_push (48 : Fin 64) false second.registers
  have h23 := sequence_eval leftProgram pushFork _ _ _ _ _ he2 he3
  have whole := sequence_eval rightProgram (sequence leftProgram pushFork) _ _ _ _ _ he1 h23
  have cost := step.codeSize parent tail acc _ _
  have accSpace : (false::second.registers 48).length≤S := by
    simp only [List.length_cons,secondAcc]
    have nonnegative : 0≤Forest.codeSize (left::right::tail) := Nat.zero_le _
    simp only [List.length_cons] at cost
    omega
  have outBound := secondBound.update S second.registers 48 (false::second.registers 48) accSpace
  have run : program.Runs (15*(S+1)+(15*(S+1)+2+1)+1) r
      (fun out => DepthFirst.Code 50 48 (left::right::tail) (false::acc) out ∧ WordBound S out) := by
    refine ⟨⟨.second (.second true),out⟩,?_,⟨?_,?_⟩,outBound⟩
    · simpa only [program,rightProgram,leftProgram,pushFork,WordProgram.sequence,WordConfig.mapState,WordPush.program,out] using whole
    · simpa only [out,Function.update_of_ne (show (50 : Fin 64)≠48 by decide)] using secondAgenda
    · simp only [out,Function.update_self,secondAcc]
  exact run.mono (by omega)

end QuartetApprox.MinCut.Word.TreeForkAgenda
