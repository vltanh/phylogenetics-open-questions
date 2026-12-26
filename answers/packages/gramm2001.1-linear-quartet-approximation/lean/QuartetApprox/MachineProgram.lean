module
public import QuartetApprox.MachineRegisters
@[expose] public section
namespace QuartetApprox

abbrev RegisterFile (K : Nat) := Fin (K+1) → List Bool

def registerSize {K : Nat} (r : RegisterFile K) : Nat := ∑ i,(r i).length

def registerFileTape {K : Nat} (r : RegisterFile K) : List Symbol :=
  registerTape (List.ofFn r)

@[simp] theorem registerFileTape_length {K : Nat} (r : RegisterFile K) :
    (registerFileTape r).length=registerSize r+(K+1) := by
  simp only [registerFileTape,registerTape_length,List.length_ofFn,List.map_ofFn,List.sum_ofFn,registerSize,Function.comp_def]

/-- Replacing one word changes the total stored length by exactly its own
length change, without an assumption about the other registers. -/
theorem registerSize_update {K : Nat} (r : RegisterFile K) (i : Fin (K+1)) (word : List Bool) :
    registerSize (Function.update r i word)+(r i).length=registerSize r+word.length := by
  have hm : i∈(Finset.univ : Finset (Fin (K+1))) := Finset.mem_univ i
  have hnew := Finset.sum_erase_add Finset.univ (fun j => (Function.update r i word j).length) hm
  have hold := Finset.sum_erase_add Finset.univ (fun j => (r j).length) hm
  have he : (∑ j∈Finset.univ.erase i,(Function.update r i word j).length)=
      ∑ j∈Finset.univ.erase i,(r j).length := by
    apply Finset.sum_congr rfl
    intro j hj
    exact congrArg List.length (Function.update_of_ne (Finset.mem_erase.mp hj).1 word r)
  simp only [Function.update_self] at hnew
  rw [he] at hnew
  dsimp [registerSize]
  omega

/-- A finite instruction set on a fixed number of bit-word registers.
These semantics are an intermediate language, not a replacement for the
repository's original machine model. -/
inductive WordInstruction (K : Nat) (Q : Type) where
  | halt
  | push (register : Fin (K+1)) (bit : Bool) (next : Q)
  | pop (register : Fin (K+1)) (empty zero one : Q)
  deriving DecidableEq,Fintype

structure WordProgram (K : Nat) (Q : Type) where
  start : Q
  code : Q → WordInstruction K Q

structure WordConfig (K : Nat) (Q : Type) where
  state : Q
  registers : RegisterFile K

namespace WordProgram
variable {K : Nat} {Q : Type}

def step (P : WordProgram K Q) (c : WordConfig K Q) : Option (WordConfig K Q) :=
  match P.code c.state with
  | .halt => none
  | .push i b next => some ⟨next,Function.update c.registers i (b::c.registers i)⟩
  | .pop i empty zero one => match c.registers i with
    | [] => some ⟨empty,c.registers⟩
    | b::bs => some ⟨if b then one else zero,Function.update c.registers i bs⟩

def run (P : WordProgram K Q) : Nat → WordConfig K Q → Option (List Bool)
  | 0,_ => none
  | fuel+1,c => match P.step c with
    | none => some (c.registers 0)
    | some next => P.run fuel next

/-- Every primitive instruction increases stored bit length by at most one.
This is the space estimate used in the explicit tape simulation. -/
theorem size_step (P : WordProgram K Q) (c next : WordConfig K Q) (h : P.step c=some next) :
    registerSize next.registers ≤ registerSize c.registers+1 := by
  cases hc : P.code c.state with
  | halt => simp [step,hc] at h
  | push i b q =>
    simp only [step,hc,Option.some.injEq] at h
    subst next
    have hm := registerSize_update c.registers i (b::c.registers i)
    simp only [List.length_cons] at hm
    dsimp only
    omega
  | pop i empty zero one =>
    cases hr : c.registers i with
    | nil =>
      simp only [step,hc,hr,Option.some.injEq] at h
      subst next
      simp only
      omega
    | cons b bs =>
      simp only [step,hc,hr,Option.some.injEq] at h
      subst next
      have hm := registerSize_update c.registers i bs
      rw [hr] at hm
      simp only [List.length_cons] at hm
      dsimp only
      omega

end WordProgram
end QuartetApprox
