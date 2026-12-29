module
public import QuartetApprox.TreeWordMaskTest
public import QuartetApprox.MachineWordCopyInto
@[expose] public section
namespace QuartetApprox.TreeWordInspect
open WordProgram
open TreeWordRelabel (unary)
set_option maxRecDepth 4000
set_option synthInstance.maxSize 10000

def maskSlots : Fin 12 → Fin 15 := ![12,1,2,3,4,5,6,7,8,9,10,11]
def copySlots : Fin 3 → Fin 15 := ![0,12,13]
theorem maskSlots_injective : Function.Injective maskSlots := by decide
theorem copySlots_injective : Function.Injective copySlots := by decide

def maskProgram := TreeWordMask.program.mapRegisters maskSlots
def copyProgram := WordProgram.copyProgram copySlots
def afterCopy := sequence maskProgram TreeWordMaskTest.program
def program := sequence copyProgram afterCopy

def maskRegisters (t : Tree Nat) (a b c : Nat) (tail : List Bool) (r : RegisterFile 14) : RegisterFile 14 :=
  Function.update (Function.update (Function.update (Function.update r 12 tail)
    5 (unary ((labels t).count a))) 6 (unary ((labels t).count b))) 7 (unary ((labels t).count c))

theorem eval_mask (t : Tree Nat) (a b c : Nat) (tail : List Bool) (r : RegisterFile 14)
    (input : r 12=outputCode t++tail) (ha : r 1=unary a) (hb : r 2=unary b) (hc : r 3=unary c)
    (h4 : r 4=[]) (h5 : r 5=[]) (h6 : r 6=[]) (h7 : r 7=[])
    (h8 : r 8=[]) (h9 : r 9=[]) (h10 : r 10=[]) (h11 : r 11=[]) :
    maskProgram.eval (TreeWordMask.clock a b c t+3) ⟨.start,r⟩=
      some ⟨.halt,maskRegisters t a b c tail r⟩ := by
  let small : RegisterFile 11 := fun i => r (maskSlots i)
  have hembed : Function.extend maskSlots small r=r :=
    extend_registerFile_self maskSlots maskSlots_injective r
  have hsmall : TreeWordMask.resultRegisters a b c t 0 tail small=
      Function.update (Function.update (Function.update (Function.update small 0 tail)
        5 (unary ((labels t).count a))) 6 (unary ((labels t).count b))) 7 (unary ((labels t).count c)) := by
    funext i
    fin_cases i <;>
      simp [TreeWordMask.resultRegisters,TreeWordMask.mark_frame,Function.update,
        small,maskSlots,h4,h5,h6,h7]
  have hfinal : Function.extend maskSlots (TreeWordMask.resultRegisters a b c t 0 tail small) r=
      maskRegisters t a b c tail r := by
    rw [hsmall,← update_extend_registers maskSlots maskSlots_injective,
      ← update_extend_registers maskSlots maskSlots_injective,
      ← update_extend_registers maskSlots maskSlots_injective,
      ← update_extend_registers maskSlots maskSlots_injective,hembed]
    rfl
  have h := TreeWordMask.eval_mask_frame maskSlots maskSlots_injective r t a b c tail small
    (by simpa [small,maskSlots] using input) (by simpa [small,maskSlots] using h4)
    (by simpa [small,maskSlots] using ha) (by simpa [small,maskSlots] using hb)
    (by simpa [small,maskSlots] using hc) (by simpa [small,maskSlots] using h8)
    (by simpa [small,maskSlots] using h9) (by simpa [small,maskSlots] using h10)
    (by simpa [small,maskSlots] using h11)
  simpa only [WordConfig.mapRegisters,hembed,hfinal,maskProgram] using h

def clock (a b c : Nat) (t : Tree Nat) (r : RegisterFile 14) : Nat :=
  (r 12).length+(r 13).length+7*(r 0).length+10+(TreeWordMask.clock a b c t+3)+6+2

def resultRegisters (a b c : Nat) (t : Tree Nat) (tail : List Bool) (r : RegisterFile 14) : RegisterFile 14 :=
  let cleared := Function.update (Function.update r 12 tail) 13 []
  if a∈labels t ∧ b∈labels t ∧ c∉labels t then Function.update cleared 14 (true::r 14) else cleared

/-- Inspect the actual first subtree in a saved source suffix, count its
three query labels by concrete instructions, then record precisely its
close-pair clade test. The original source suffix is preserved. -/
theorem eval_inspect (t : Tree Nat) (unique : (labels t).Nodup) (a b c : Nat)
    (tail : List Bool) (r : RegisterFile 14)
    (input : r 0=outputCode t++tail) (ha : r 1=unary a) (hb : r 2=unary b) (hc : r 3=unary c)
    (h4 : r 4=[]) (h5 : r 5=[]) (h6 : r 6=[]) (h7 : r 7=[])
    (h8 : r 8=[]) (h9 : r 9=[]) (h10 : r 10=[]) (h11 : r 11=[]) :
    ∃ final, program.eval (clock a b c t r) ⟨program.start,r⟩=some final ∧
      final.registers=resultRegisters a b c t tail r := by
  let r1 := copyRegisters copySlots r
  have hcopy := copyProgram_eval copySlots copySlots_injective r
  have hmask := eval_mask t a b c tail r1
    (by simpa [r1,copyRegisters,copySlots,Function.update] using input) (by simpa [r1,copyRegisters,copySlots,Function.update] using ha)
    (by simpa [r1,copyRegisters,copySlots,Function.update] using hb)
    (by simpa [r1,copyRegisters,copySlots,Function.update] using hc)
    (by simpa [r1,copyRegisters,copySlots,Function.update] using h4)
    (by simpa [r1,copyRegisters,copySlots,Function.update] using h5)
    (by simpa [r1,copyRegisters,copySlots,Function.update] using h6)
    (by simpa [r1,copyRegisters,copySlots,Function.update] using h7)
    (by simpa [r1,copyRegisters,copySlots,Function.update] using h8)
    (by simpa [r1,copyRegisters,copySlots,Function.update] using h9)
    (by simpa [r1,copyRegisters,copySlots,Function.update] using h10)
    (by simpa [r1,copyRegisters,copySlots,Function.update] using h11)
  let r2 := maskRegisters t a b c tail r1
  have htest := TreeWordMaskTest.eval_test (decide (a∈labels t)) (decide (b∈labels t))
    (decide (c∈labels t)) r2
    (by simp [r2,maskRegisters,Function.update,TreeWordMaskTest.unary_count t unique a])
    (by simp [r2,maskRegisters,Function.update,TreeWordMaskTest.unary_count t unique b])
    (by simp [r2,maskRegisters,TreeWordMaskTest.unary_count t unique c])
  have hafter := sequence_eval maskProgram TreeWordMaskTest.program _ _ _ _ _ hmask htest
  have hall := sequence_eval copyProgram afterCopy _ _ _ _ _ hcopy hafter
  have hfinal : TreeWordMaskTest.resultRegisters (decide (a∈labels t)) (decide (b∈labels t))
      (decide (c∈labels t)) r2=resultRegisters a b c t tail r := by
    dsimp only [TreeWordMaskTest.resultRegisters,resultRegisters]
    simp only [Bool.and_eq_true,Bool.not_eq_true',decide_eq_true_eq]
    split_ifs <;>
      funext j <;> fin_cases j <;>
      simp_all [r2,r1,maskRegisters,copyRegisters,copySlots,Function.update]
  have hclock : (r (copySlots 1)).length+(r (copySlots 2)).length+7*(r (copySlots 0)).length+10+
      ((TreeWordMask.clock a b c t+3)+6+1)+1=clock a b c t r := by
    simp only [copySlots,clock,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val]
    omega
  rw [hclock] at hall
  refine ⟨⟨.second (.second .halt),resultRegisters a b c t tail r⟩,?_,rfl⟩
  rw [show program.start=.first copyProgram.start from rfl]
  simpa only [WordConfig.mapState,hfinal,program,copyProgram] using hall

end QuartetApprox.TreeWordInspect
