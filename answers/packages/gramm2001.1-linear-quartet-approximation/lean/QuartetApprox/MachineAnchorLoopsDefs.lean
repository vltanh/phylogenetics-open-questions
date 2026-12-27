module
public import QuartetApprox.MachineAnchorBody
public import QuartetApprox.MachineWordBits
@[expose] public section
namespace QuartetApprox.AnchorInputMachine
open WordProgram

def fourthLoop := rangeProgram quadBody (![1,11,15] : Fin 3 → Fin 20) 7
def thirdLoop := rangeProgram fourthLoop (![1,10,14] : Fin 3 → Fin 20) 6
def secondLoop := rangeProgram thirdLoop (![1,9,13] : Fin 3 → Fin 20) 5
def quadrupleLoops := rangeProgram secondLoop (![1,8,12] : Fin 3 → Fin 20) 4

def headerParser := UnaryHead.program.mapRegisters (![0,1] : Fin 2 → Fin 20)

def setup := sequence (clearProgram (1 : Fin 20))
  (sequence (clearProgram (3 : Fin 20))
    (sequence (clearProgram (16 : Fin 20))
      (sequence (clearProgram (17 : Fin 20))
        (sequence (clearProgram (18 : Fin 20)) headerParser))))

def finish := sequence (WordMove.program.mapRegisters (![3,0] : Fin 2 → Fin 20))
  (sequence (copyProgram (![1,19,18] : Fin 3 → Fin 20))
    (sequence (WordDrop.program (19 : Fin 20))
      (sequence (WordPush.program (0 : Fin 20) false)
        (WordMove.program.mapRegisters (![19,0] : Fin 2 → Fin 20)))))

/-- Uniform finite source preprocessing code. The input and saved unary
anchor are in registers0 and2. Every input-dependent bound and coordinate
lives in ordinary bit-word registers, never in the controller's state. -/
def program := sequence setup (sequence quadrupleLoops finish)

set_option maxRecDepth 10000 in
theorem program_finite : Finite (Control program) := by
  letI : Finite (Control quadBody) := quadBody_finite
  letI : Fintype (Control quadBody) := Fintype.ofFinite _
  infer_instance

end QuartetApprox.AnchorInputMachine
