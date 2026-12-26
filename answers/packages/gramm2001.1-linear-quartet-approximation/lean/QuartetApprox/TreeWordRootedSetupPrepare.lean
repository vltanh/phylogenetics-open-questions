module
public import QuartetApprox.TreeWordRootedSetupSeeds
@[expose] public section
namespace QuartetApprox.TreeWordRootedSetup
open WordProgram TreeWordClasses
open TreeWordRelabel (unary)

theorem profileSlots_injective {K b : Nat} (l : Layout K b) (h : WellFormed l) :
    Function.Injective (profileSlots l) := by
  have hp0 := h.core_outside 0 0
  have hp12 := h.core_outside 0 12
  have hs := h.slot_injective.ne (show (0 : Fin 32)≠12 by decide)
  intro i j he
  fin_cases i <;> fin_cases j <;> simp_all [profileSlots,Layout.profile]

theorem headerCopySlots_injective {K b : Nat} (l : Layout K b) (h : WellFormed l) :
    Function.Injective (headerCopySlots l) := by
  have hp18 := h.core_outside 0 18
  have hp13 := h.core_outside 0 13
  have hs := h.slot_injective.ne (show (18 : Fin 32)≠13 by decide)
  intro i j he
  fin_cases i <;> fin_cases j <;> simp_all [headerCopySlots,Layout.profile]

theorem headerSlots_injective {K b : Nat} (l : Layout K b) (loop : Fin 3 → Fin (K+1))
    (g : LoopWellFormed l loop) : Function.Injective (headerSlots l loop) := by
  have hs := g.outside_prefix 0 18
  intro i j he
  fin_cases i <;> fin_cases j <;> simp_all [headerSlots]

theorem preparedRegisters_frame {K b : Nat} (l : Layout K b) (loop : Fin 3 → Fin (K+1))
    (r : RegisterFile K) (n : Nat) (data : Profile) :
    StreamFrame (prepareWrites l loop) (preparedRegisters l loop r n data) r := by
  intro j outside
  have sep : j≠l.profile ∧ j≠l.slot 12 ∧ j≠l.slot 18 ∧ j≠l.slot 13 ∧ j≠loop 0 := by
    simpa only [prepareWrites,Finset.mem_insert,Finset.mem_singleton,not_or] using outside
  simp [preparedRegisters,copyRegisters,profileSlots,headerCopySlots,Function.update,
    sep.1,sep.2.1,sep.2.2.1,sep.2.2.2.1,sep.2.2.2.2]

theorem prepare_runs {K b : Nat} (l : Layout K b) (h : WellFormed l)
    (loop : Fin 3 → Fin (K+1)) (g : LoopWellFormed l loop)
    (n S : Nat) (data : Profile) (r : RegisterFile K) (small : WordBound S r)
    (input : r (l.slot 0)=inputCode 3 n data) (inputSize : (inputCode 3 n data).length≤S) :
    (prepare l loop).Runs (40*(S+1)) r (fun final =>
      final=preparedRegisters l loop r n data ∧ WordBound S final) := by
  obtain ⟨a,ha,haeq,hasmall⟩ := TreeWordAnchor.copy_runs (profileSlots l) (profileSlots_injective l h) S r small
  obtain ⟨c,hc,hceq,hcsmall⟩ := TreeWordAnchor.copy_runs (headerCopySlots l) (headerCopySlots_injective l h) S a.registers hasmall
  let cleared := Function.update c.registers (loop 0) []
  have hclear := eval_clearProgram (loop 0) c.registers
  have hi : cleared ((headerSlots l loop) 0)=unary n++false::tagStream ((choose 3 (List.range n)).map data) := by
    change cleared (l.slot 18)=_
    rw [show cleared (l.slot 18)=c.registers (l.slot 18) from
      Function.update_of_ne (Ne.symm (g.outside_prefix 0 18)) _ _,hceq]
    change copyRegisters (headerCopySlots l) a.registers ((headerCopySlots l) 1)=_
    rw [copyRegisters_target,haeq]
    change copyRegisters (profileSlots l) r ((profileSlots l) 1)=_
    rw [copyRegisters_target]
    simpa only [profileSlots,Matrix.cons_val_zero,inputCode_tagStream,unary] using input
  have he : cleared ((headerSlots l loop) 1)=[] := Function.update_self _ _ _
  have hparse := TreeWordLeaf.eval_read_saved (headerSlots l loop) (headerSlots_injective l loop g)
    cleared n (tagStream ((choose 3 (List.range n)).map data)) hi he
  let out := Function.update (Function.update cleared (l.slot 18)
    (tagStream ((choose 3 (List.range n)).map data))) (loop 0) (unary n)
  have outEq : out=preparedRegisters l loop r n data := by
    simp only [out,cleared,hceq,haeq,preparedRegisters]
  have nS : n≤S := by have hl := inputCode_length_tagStream 3 n data; omega
  have tailS : (tagStream ((choose 3 (List.range n)).map data)).length≤S := by
    have hl := inputCode_length_tagStream 3 n data
    rw [tagStream_length,List.length_map]
    omega
  have outSmall : WordBound S out :=
    WordBound.update S _ (WordBound.update S _
      (WordBound.update S _ hcsmall (loop 0) [] (by simp)) (l.slot 18) _ tailS)
      (loop 0) (unary n) (by simpa only [unary,List.length_replicate] using nS)
  have hlast := sequence_eval (clearProgram (loop 0)) (TreeWordLeaf.program.mapRegisters (headerSlots l loop))
    _ _ _ _ _ hclear hparse
  have hmid := sequence_eval (copyProgram (headerCopySlots l))
    (sequence (clearProgram (loop 0)) (TreeWordLeaf.program.mapRegisters (headerSlots l loop)))
    _ _ _ _ _ hc hlast
  have hall := sequence_eval (copyProgram (profileSlots l))
    (sequence (copyProgram (headerCopySlots l))
      (sequence (clearProgram (loop 0)) (TreeWordLeaf.program.mapRegisters (headerSlots l loop))))
    _ _ _ _ _ ha hmid
  have hr : (prepare l loop).Runs
      (10*(S+1)+(10*(S+1)+((c.registers (loop 0)).length+2+(2*n+2)+1)+1)+1) r
      (fun final => final=preparedRegisters l loop r n data ∧ WordBound S final) := by
    refine ⟨_,hall,?_,outSmall⟩
    exact outEq
  exact hr.mono (by have hs := hcsmall (loop 0); omega)

end QuartetApprox.TreeWordRootedSetup
