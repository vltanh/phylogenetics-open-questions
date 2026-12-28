module
public import QuartetApprox.MachineWordPrimitives
@[expose] public section
namespace QuartetApprox

/-- Two bits encode each of the original three tape symbols. -/
def symbolFirst : Symbol → Bool
  | .blank => false
  | .bit b => b

def symbolSecond : Symbol → Bool
  | .blank => false
  | .bit b => !b

def decodeSymbol (a b : Bool) : Symbol :=
  if a then if b then .blank else .bit true
  else if b then .bit false else .blank

@[simp] theorem decodeSymbol_code (s : Symbol) : decodeSymbol (symbolFirst s) (symbolSecond s)=s := by
  cases s with
  | blank => rfl
  | bit b => cases b <;> rfl

def encodeSymbols (xs : List Symbol) : List Bool :=
  xs.flatMap (fun s => [symbolFirst s,symbolSecond s])

@[simp] theorem encodeSymbols_nil : encodeSymbols []=[] := rfl
@[simp] theorem encodeSymbols_cons (s : Symbol) (xs : List Symbol) :
    encodeSymbols (s::xs)=symbolFirst s::symbolSecond s::encodeSymbols xs := rfl
@[simp] theorem encodeSymbols_append (a b : List Symbol) :
    encodeSymbols (a++b)=encodeSymbols a++encodeSymbols b := by
  simp only [encodeSymbols,List.flatMap_append]
@[simp] theorem encodeSymbols_length (xs : List Symbol) : (encodeSymbols xs).length=2*xs.length := by
  induction xs with
  | nil => rfl
  | cons s ss ih => simp only [encodeSymbols_cons,List.length_cons,ih]; omega

inductive MachineCallState (M : Machine) where
  | clearLeft
  | clearRight
  | clearTemp
  | inputHead
  | inputRest (here : Symbol)
  | inputEmit (here : Symbol) (b : Bool)
  | inputEmitSecond (here : Symbol) (b : Bool)
  | reverseRight (here : Symbol)
  | rightEmit (here : Symbol) (b : Bool)
  | step (q : Fin (M.states+1)) (here : Symbol)
  | writeHead (q : Fin (M.states+1)) (written : Symbol) (dir : Bool)
  | readCurrent (q : Fin (M.states+1)) (dir : Bool)
  | readSecond (q : Fin (M.states+1)) (dir first : Bool)
  | extract (here : Symbol)
  | extractRead
  | extractSecond (first : Bool)
  | output
  | outputEmit (b : Bool)
  | clearLeftAfter
  | clearRightAfter
  | halt
  deriving DecidableEq,Fintype

namespace MachineCall
open WordProgram

def writeRegister (dir : Bool) : Fin 4 := if dir then 1 else 2

def readRegister (dir : Bool) : Fin 4 := if dir then 2 else 1

def outputInstruction (M : Machine) : WordInstruction 3 (MachineCallState M) :=
  .pop 3 .clearLeftAfter (.outputEmit false) (.outputEmit true)

def extractInstruction (M : Machine) (here : Symbol) : WordInstruction 3 (MachineCallState M) :=
  match here with
  | .blank => outputInstruction M
  | .bit b => .push 3 b .extractRead

/-- A finite word program simulates the supplied machine's actual finite
transition table. Variable tape contents are stored only in word registers.
Registers0,1,2,3 are input/output, left tape, right tape and temporary work. -/
def program (M : Machine) : WordProgram 3 (MachineCallState M) where
  start := .clearLeft
  code q := match q with
    | .clearLeft => .pop 1 .clearRight .clearLeft .clearLeft
    | .clearRight => .pop 2 .clearTemp .clearRight .clearRight
    | .clearTemp => .pop 3 .inputHead .clearTemp .clearTemp
    | .inputHead => .pop 0 (.inputRest .blank) (.inputRest (.bit false)) (.inputRest (.bit true))
    | .inputRest here => .pop 0 (.reverseRight here) (.inputEmit here false) (.inputEmit here true)
    | .inputEmit here b => .push 3 (symbolFirst (.bit b)) (.inputEmitSecond here b)
    | .inputEmitSecond here b => .push 3 (symbolSecond (.bit b)) (.inputRest here)
    | .reverseRight here => .pop 3 (.step 0 here) (.rightEmit here false) (.rightEmit here true)
    | .rightEmit here b => .push 2 b (.reverseRight here)
    | .step q here => match M.transition q here with
      | none => extractInstruction M here
      | some (next,written,dir) =>
        .push (writeRegister dir) (symbolSecond written) (.writeHead next written dir)
    | .writeHead next written dir => .push (writeRegister dir) (symbolFirst written) (.readCurrent next dir)
    | .readCurrent next dir => .pop (readRegister dir) (.step next .blank)
        (.readSecond next dir false) (.readSecond next dir true)
    | .readSecond next dir first => .pop (readRegister dir) (.step next .blank)
        (.step next (decodeSymbol first false)) (.step next (decodeSymbol first true))
    | .extract here => extractInstruction M here
    | .extractRead => .pop 2 .output (.extractSecond false) (.extractSecond true)
    | .extractSecond first => .pop 2 .output
        (.extract (decodeSymbol first false)) (.extract (decodeSymbol first true))
    | .output => outputInstruction M
    | .outputEmit b => .push 0 b .output
    | .clearLeftAfter => .pop 1 .clearRightAfter .clearLeftAfter .clearLeftAfter
    | .clearRightAfter => .pop 2 .halt .clearRightAfter .clearRightAfter
    | .halt => .halt

/-- Tape encodings at the entry of a simulated machine transition. -/
def registers (left right : List Symbol) : RegisterFile 3 :=
  ![[],encodeSymbols left,encodeSymbols right,[]]

end MachineCall
end QuartetApprox
