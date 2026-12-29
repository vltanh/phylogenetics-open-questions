module
public import QuartetApprox.MachineWordEval
@[expose] public section
namespace QuartetApprox

namespace WordInstruction
def mapRegisters {K L : Nat} {Q : Type} (slot : Fin (K+1) → Fin (L+1)) :
    WordInstruction K Q → WordInstruction L Q
  | .halt => .halt
  | .push i b next => .push (slot i) b next
  | .pop i empty zero one => .pop (slot i) empty zero one
end WordInstruction

namespace WordConfig
noncomputable def mapRegisters {K L : Nat} {Q : Type}
    (slot : Fin (K+1) → Fin (L+1)) (frame : RegisterFile L) (c : WordConfig K Q) :
    WordConfig L Q := ⟨c.state,Function.extend slot c.registers frame⟩
end WordConfig

namespace WordProgram
variable {K L : Nat} {Q : Type}

/-- Only the fixed register indices in the finite instruction table change.
No operation is added to the word language. -/
def mapRegisters (P : WordProgram K Q) (slot : Fin (K+1) → Fin (L+1)) : WordProgram L Q :=
  ⟨P.start,fun q => (P.code q).mapRegisters slot⟩

theorem update_extend_registers (slot : Fin (K+1) → Fin (L+1)) (hi : Function.Injective slot)
    (r : RegisterFile K) (frame : RegisterFile L) (i : Fin (K+1)) (word : List Bool) :
    Function.update (Function.extend slot r frame) (slot i) word=
      Function.extend slot (Function.update r i word) frame := by
  funext j
  by_cases hj : ∃ k,slot k=j
  · obtain ⟨k,rfl⟩ := hj
    simp only [hi.extend_apply]
    by_cases hki : k=i
    · subst k
      simp
    · simp [Function.update_of_ne hki,Function.update_of_ne (hi.ne hki),hi.extend_apply]
  · have hji : j≠slot i := by rintro rfl; exact hj ⟨i,rfl⟩
    simp [Function.update_of_ne hji,Function.extend_apply' _ _ _ hj]

theorem step_mapRegisters (P : WordProgram K Q) (slot : Fin (K+1) → Fin (L+1))
    (hi : Function.Injective slot) (frame : RegisterFile L) (c : WordConfig K Q) :
    (P.mapRegisters slot).step (c.mapRegisters slot frame)=
      (P.step c).map (WordConfig.mapRegisters slot frame) := by
  cases hc : P.code c.state with
  | halt => simp [step,mapRegisters,WordConfig.mapRegisters,WordInstruction.mapRegisters,hc]
  | push i b next =>
    simp only [step,mapRegisters,WordConfig.mapRegisters,WordInstruction.mapRegisters,hc,
      hi.extend_apply,Option.map_some,update_extend_registers slot hi]
  | pop i empty zero one =>
    cases hr : c.registers i with
    | nil =>
      simp only [step,mapRegisters,WordConfig.mapRegisters,WordInstruction.mapRegisters,hc,
        hi.extend_apply,hr,Option.map_some]
    | cons b bs =>
      simp only [step,mapRegisters,WordConfig.mapRegisters,WordInstruction.mapRegisters,hc,
        hi.extend_apply,hr,Option.map_some,update_extend_registers slot hi]

/-- A subprogram uses its assigned registers and preserves every other
caller register. Its word-instruction clock is unchanged. -/
theorem eval_mapRegisters (P : WordProgram K Q) (slot : Fin (K+1) → Fin (L+1))
    (hi : Function.Injective slot) (frame : RegisterFile L) (fuel : Nat) (c : WordConfig K Q) :
    (P.mapRegisters slot).eval fuel (c.mapRegisters slot frame)=
      (P.eval fuel c).map (WordConfig.mapRegisters slot frame) := by
  induction fuel generalizing c with
  | zero => rfl
  | succ fuel ih =>
    rw [eval,step_mapRegisters P slot hi frame c]
    cases hs : P.step c with
    | none => simp only [eval,hs,Option.map_none,Option.map_some]
    | some next => simpa only [eval,hs,Option.map_some] using ih next

end WordProgram
end QuartetApprox
