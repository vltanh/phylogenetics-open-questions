module
public import QuartetApprox.TreeWordLeaf
public import QuartetApprox.MachineWordCompare
public import QuartetApprox.MachineWordBranch
@[expose] public section
namespace QuartetApprox

inductive TreeWordFlagState where | start | restore | halt
  deriving DecidableEq
instance : Fintype TreeWordFlagState where
  elems := {.start,.restore,.halt}
  complete q := by cases q <;> simp

namespace TreeWordFlag
open WordProgram
variable {K : Nat}

/-- A finite conditional increment; the false branch uses a genuine push/pop
return and preserves every register. -/
def program (test : Bool) (flag scratch : Fin (K+1)) : WordProgram K TreeWordFlagState where
  start := .start
  code q := match q with
    | .start => if test then .push flag true .halt else .push scratch false .restore
    | .restore => .pop scratch .halt .halt .halt
    | .halt => .halt

theorem eval_flag (test : Bool) (flag scratch : Fin (K+1)) (r : RegisterFile K) :
    (program test flag scratch).eval 3 ⟨.start,r⟩=
      some ⟨.halt,if test then Function.update r flag (true::r flag) else r⟩ := by
  cases test <;> simp [eval,step,program,Function.update_idem,Function.update_eq_self]

def clearWork (slot : Fin 5 → Fin (K+1)) :=
  sequence (clearProgram (slot 2)) (sequence (clearProgram (slot 3)) (clearProgram (slot 4)))

def clearRegisters (slot : Fin 5 → Fin (K+1)) (r : RegisterFile K) : RegisterFile K :=
  Function.update (Function.update (Function.update r (slot 2) []) (slot 3) []) (slot 4) []

theorem eval_clearWork (slot : Fin 5 → Fin (K+1)) (hi : Function.Injective slot) (r : RegisterFile K) :
    (clearWork slot).eval ((r (slot 2)).length+(r (slot 3)).length+(r (slot 4)).length+8)
      ⟨(clearWork slot).start,r⟩=some ⟨.second (.second true),clearRegisters slot r⟩ := by
  let r1 := Function.update r (slot 2) []
  let r2 := Function.update r1 (slot 3) []
  let r3 := Function.update r2 (slot 4) []
  have h23 : slot 2≠slot 3 := hi.ne (by decide)
  have h24 : slot 2≠slot 4 := hi.ne (by decide)
  have h34 : slot 3≠slot 4 := hi.ne (by decide)
  have hfirst := eval_clearProgram (slot 2) r
  have hsecond : (clearProgram (slot 3)).eval ((r (slot 3)).length+2) ⟨false,r1⟩=some ⟨true,r2⟩ := by
    simpa only [r1,r2,Function.update_of_ne (Ne.symm h23)] using eval_clearProgram (slot 3) r1
  have hthird : (clearProgram (slot 4)).eval ((r (slot 4)).length+2) ⟨false,r2⟩=some ⟨true,r3⟩ := by
    simpa only [r1,r2,r3,Function.update_of_ne (Ne.symm h24),Function.update_of_ne (Ne.symm h34)] using
      eval_clearProgram (slot 4) r2
  have hlast := sequence_eval (clearProgram (slot 3)) (clearProgram (slot 4)) _ _ _ _ _ hsecond hthird
  have hall := sequence_eval (clearProgram (slot 2)) (sequence (clearProgram (slot 3)) (clearProgram (slot 4)))
    _ _ _ _ _ hfirst hlast
  convert hall using 1 <;> congr 1 <;> omega

theorem clear_compared (slot : Fin 5 → Fin (K+1)) (hi : Function.Injective slot)
    (a b : Nat) (r : RegisterFile K) (h₂ : r (slot 2)=[]) (h₃ : r (slot 3)=[]) (h₄ : r (slot 4)=[]) :
    clearRegisters slot (UnaryCompare.compareRegisters slot a b r)=r := by
  funext j
  by_cases hj₂ : j=slot 2
  · subst j
    simp [clearRegisters,UnaryCompare.compareRegisters,Function.update,hi.eq_iff,h₂]
  by_cases hj₃ : j=slot 3
  · subst j
    simp [clearRegisters,UnaryCompare.compareRegisters,Function.update,hi.eq_iff,h₃]
  by_cases hj₄ : j=slot 4
  · subst j
    simp [clearRegisters,UnaryCompare.compareRegisters,Function.update,hi.eq_iff,h₄]
  simp [clearRegisters,UnaryCompare.compareRegisters,Function.update,hj₂,hj₃,hj₄]

def equalBit : UnaryCompareState → Bool
  | .equal => true
  | _ => false

@[simp] theorem equalBit_result (a b : Nat) : equalBit (UnaryCompare.result a b)=decide (a=b) := by
  unfold UnaryCompare.result
  split_ifs <;> simp_all [equalBit] <;> omega

abbrev CopyControl := SequenceState Bool (SequenceState Bool WordCopyState)
abbrev CompareControl := SequenceState CopyControl (SequenceState CopyControl UnaryCompareState)

def equalContinuation (slot : Fin 5 → Fin (K+1)) (flag scratch : Fin (K+1)) (q : CompareControl) :=
  sequence (clearWork slot) (program (match q with | .second (.second order) => equalBit order | _ => false) flag scratch)

def equalProgram (slot : Fin 5 → Fin (K+1)) (flag scratch : Fin (K+1)) :=
  branch (UnaryCompare.preserveProgram slot) (equalContinuation slot flag scratch)

def equalClock (a b : Nat) : Nat :=
  7*a+7*b+2*min a b+(a-b-1)+(b-a-1)+38

/-- Concrete saved-label equality test with conditional hit counting. It
clears all comparison work before updating the requested hit flag. -/
theorem eval_equalProgram (slot : Fin 5 → Fin (K+1)) (hi : Function.Injective slot)
    (flag scratch : Fin (K+1)) (a b : Nat) (r : RegisterFile K)
    (ha : r (slot 0)=List.replicate a true) (hb : r (slot 1)=List.replicate b true)
    (h₂ : r (slot 2)=[]) (h₃ : r (slot 3)=[]) (h₄ : r (slot 4)=[]) :
    ∃ final, (equalProgram slot flag scratch).eval (equalClock a b)
      ⟨(equalProgram slot flag scratch).start,r⟩=some final ∧
      final.registers=(if a=b then Function.update r flag (true::r flag) else r) := by
  have hcompare := UnaryCompare.preserveProgram_eval slot hi a b r ha hb
  simp only [h₂,h₃,h₄,List.length_nil,Nat.zero_add] at hcompare
  have hc₂ : UnaryCompare.compareRegisters slot a b r (slot 2)=List.replicate (a-b-1) true := by
    simp [UnaryCompare.compareRegisters,Function.update,hi.eq_iff]
  have hc₃ : UnaryCompare.compareRegisters slot a b r (slot 3)=List.replicate (b-a-1) true := by
    simp [UnaryCompare.compareRegisters,Function.update,hi.eq_iff]
  have hc₄ : UnaryCompare.compareRegisters slot a b r (slot 4)=[] := by
    simp [UnaryCompare.compareRegisters,Function.update,hi.eq_iff]
  have hclear : (clearWork slot).eval ((a-b-1)+(b-a-1)+8)
      ⟨(clearWork slot).start,UnaryCompare.compareRegisters slot a b r⟩=
      some ⟨.second (.second true),r⟩ := by
    simpa only [hc₂,hc₃,hc₄,List.length_replicate,List.length_nil,Nat.add_zero,
      clear_compared slot hi a b r h₂ h₃ h₄] using eval_clearWork slot hi (UnaryCompare.compareRegisters slot a b r)
  have hflag := eval_flag (equalBit (UnaryCompare.result a b)) flag scratch r
  have hbody := sequence_eval (clearWork slot) (program (equalBit (UnaryCompare.result a b)) flag scratch)
    _ _ _ _ _ hclear hflag
  have hbranch := branch_eval (UnaryCompare.preserveProgram slot) (equalContinuation slot flag scratch)
    _ _ _ _ _ hcompare hbody
  have hclock : (7*a+7*b+2*min a b+25)+(((a-b-1)+(b-a-1)+8)+3+1)+1=equalClock a b := by
    dsimp [equalClock]
    omega
  rw [hclock] at hbranch
  refine ⟨⟨.second (.second (.second (UnaryCompare.result a b))) (.second .halt),
    if equalBit (UnaryCompare.result a b) then Function.update r flag (true::r flag) else r⟩,?_,?_⟩
  · have hstart : (equalProgram slot flag scratch).start=.first (UnaryCompare.preserveProgram slot).start := rfl
    rw [hstart]
    simpa only [equalProgram,WordConfig.mapState] using hbranch
  · simp only [equalBit_result,decide_eq_true_eq]

theorem equalClock_bound (a b : Nat) : equalClock a b≤40*(a+b+1) := by
  have hmin := Nat.min_le_left a b
  have hs₁ := Nat.sub_le (a-b) 1
  have hs₂ := Nat.sub_le (b-a) 1
  have hs₃ := Nat.sub_le a b
  have hs₄ := Nat.sub_le b a
  dsimp [equalClock]
  omega

end TreeWordFlag
end QuartetApprox
