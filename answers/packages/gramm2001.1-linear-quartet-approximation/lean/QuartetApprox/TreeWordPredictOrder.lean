module
public import QuartetApprox.TreeWordPredictOrderData
@[expose] public section
namespace QuartetApprox.TreeWordPredictOrder
open WordProgram TreeWordScoreGuard
open TreeWordRelabel (unary)
set_option maxRecDepth 6000
set_option synthInstance.maxSize 20000

def rawValue (value : Fin 3) := sequence (clearProgram (20 : Fin 32))
  (TreeWordConstant.program (unary value.val) 20)
def writeValue (value : Fin 3) := family rawValue value

theorem rawValue_eval (value : Fin 3) (r : Registers) :
    (rawValue value).eval ((r 20).length+value.val+4) ⟨(rawValue value).start,r⟩=
      some ⟨.second 0,Function.update r 20 (unary value.val)⟩ := by
  have hc := eval_clearProgram (20 : Fin 32) r
  have hw := TreeWordConstant.eval_prepend (unary value.val) (20 : Fin 32) (Function.update r 20 [])
  simp only [TreeWordRelabel.unary_length,Function.update_self,List.append_nil,Function.update_idem] at hw
  have h := sequence_eval (clearProgram (20 : Fin 32)) (TreeWordConstant.program (unary value.val) 20)
    _ _ _ _ _ hc hw
  have ht : (r 20).length+2+(value.val+1)+1=(r 20).length+value.val+4 := by omega
  rw [ht] at h
  rw [show (rawValue value).start=.first false from rfl]
  simpa only [rawValue,WordConfig.mapState] using h

theorem write_runs (S : Nat) (reference r : Registers) (h : Good S reference r) (value : Fin 3) :
    (writeValue value).Runs ((reference 20).length+6) r
      (Result S reference (reference 18) (unary value.val)) := by
  have he := family_eval rawValue value ((r 20).length+value.val+4) ⟨(rawValue value).start,r⟩
  rw [rawValue_eval,Option.map_some] at he
  have h18 := h.1 18 (by decide) (by decide) (by decide)
  have h20 := h.1 20 (by decide) (by decide) (by decide)
  have hreg : Function.update r 20 (unary value.val)=withIO r (reference 18) (unary value.val) := by
    rw [← h18]
    simp only [withIO,Function.update_eq_self]
  have hr : (writeValue value).Runs ((r 20).length+value.val+4) r
      (Result S reference (reference 18) (unary value.val)) := by
    refine ⟨⟨⟨value,.second 0⟩,Function.update r 20 (unary value.val)⟩,?_,?_⟩
    · rw [show (writeValue value).start=⟨value,(rawValue value).start⟩ from rfl]
      simpa only [writeValue,WordConfig.mapState] using he
    · rw [hreg]
      exact withIO_good S reference r _ _ h
  exact hr.mono (by rw [h20]; have hv := value.isLt; omega)

structure Environment (S x a b : Nat) (reference : Registers) : Prop where
  xcode : reference 12=unary x
  acode : reference 13=unary a
  bcode : reference 14=unary b
  xbound : x ≤ S
  abound : a ≤ S
  bbound : b ≤ S

def inner := compareGuard (comparisonSlots 12 14) .lt (writeValue 1) (writeValue 2)
def wordProgram := compareGuard (comparisonSlots 12 13) .lt (writeValue 0) inner
def program := sequence wordProgram (TreeWordFiniteDecode.program 2 (20 : Fin 32))

theorem inner_runs (S x a b : Nat) (reference r : Registers) (env : Environment S x a b reference)
    (h : Good S reference r) :
    inner.Runs (26*(S+1)+((reference 20).length+6)) r
      (Result S reference (reference 18) (unary (if x<b then 1 else 2))) := by
  refine guard_runs S x b 12 14 (by decide) reference r h
    ((h.1 12 (by decide) (by decide) (by decide)).trans env.xcode)
    ((h.1 14 (by decide) (by decide) (by decide)).trans env.bcode)
    env.xbound env.bbound .lt _ _ ((reference 20).length+6) _ ?_ ?_
  · intro hf r' hg
    have hl := (compareTerminal_lt _ _ _).mp hf
    simpa only [hl,ite_true,Fin.val_one] using write_runs S reference r' hg 1
  · intro hf r' hg
    have hl : ¬x<b := fun hl => hf ((compareTerminal_lt _ _ _).mpr hl)
    simpa only [hl,ite_false,show (2 : Fin 3).val=2 from rfl] using write_runs S reference r' hg 2

theorem word_runs (S x a b : Nat) (reference r : Registers) (env : Environment S x a b reference)
    (h : Good S reference r) (oldAcc : (reference 20).length ≤ S) :
    wordProgram.Runs (60*(S+1)) r
      (Result S reference (reference 18) (unary (position x a b).val)) := by
  have hr : wordProgram.Runs (26*(S+1)+(26*(S+1)+((reference 20).length+6))) r
      (Result S reference (reference 18) (unary (position x a b).val)) := by
    refine guard_runs S x a 12 13 (by decide) reference r h
      ((h.1 12 (by decide) (by decide) (by decide)).trans env.xcode)
      ((h.1 13 (by decide) (by decide) (by decide)).trans env.acode)
      env.xbound env.abound .lt _ _ (26*(S+1)+((reference 20).length+6)) _ ?_ ?_
    · intro hf r' hg
      have hl := (compareTerminal_lt _ _ _).mp hf
      have hw := write_runs S reference r' hg 0
      have hm := hw.mono (show (reference 20).length+6 ≤ 26*(S+1)+((reference 20).length+6) by omega)
      simpa [position,hl] using hm
    · intro hf r' hg
      have hl : ¬x<a := fun hl => hf ((compareTerminal_lt _ _ _).mpr hl)
      have hi := inner_runs S x a b reference r' env hg
      by_cases hxb : x<b <;> simpa [position,hl,hxb] using hi
  exact hr.mono (by omega)

theorem clear_acc_result (S : Nat) (reference r : Registers) (source word : List Bool)
    (h : Result S reference source word r) :
    Result S reference source [] (Function.update r 20 []) := by
  constructor
  · intro j h29 h30 h31
    by_cases h20 : j=20
    · subst j; simp [withIO]
    · simpa only [withIO,Function.update_of_ne h20] using h.1 j h29 h30 h31
  · simpa only [WorkBound,Function.update_of_ne (show (29 : Fin 32)≠20 by decide),
      Function.update_of_ne (show (30 : Fin 32)≠20 by decide),
      Function.update_of_ne (show (31 : Fin 32)≠20 by decide)] using h.2

/-- Two actual comparisons determine the inserted leaf's finite position;
the bounded unary decoder returns that position in finite control. -/
theorem eval_order (S x a b : Nat) (reference r : Registers) (env : Environment S x a b reference)
    (h : Good S reference r) (oldAcc : (reference 20).length ≤ S) :
    ∃ final : Registers,program.eval (70*(S+1)) ⟨program.start,r⟩=
      some ⟨.second (.done (position x a b)),final⟩ ∧ Result S reference (reference 18) [] final := by
  obtain ⟨middle,he,hpost⟩ := word_runs S x a b reference r env h oldAcc
  have hword : middle.registers 20=unary (position x a b).val := by
    simpa [withIO] using hpost.1 20 (by decide) (by decide) (by decide)
  have hd := TreeWordFiniteDecode.eval_decode 2 (20 : Fin 32) (position x a b) middle.registers hword
  have hseq := sequence_eval wordProgram (TreeWordFiniteDecode.program 2 (20 : Fin 32))
    _ _ _ _ _ he hd
  have ht : 60*(S+1)+((position x a b).val+2)+1 ≤ 70*(S+1) := by
    have hv := (position x a b).isLt
    omega
  have hp := program.eval_add_fuel _ (70*(S+1)-(60*(S+1)+((position x a b).val+2)+1)) _ _ hseq
  refine ⟨Function.update middle.registers 20 [],?_,clear_acc_result S reference middle.registers _ _ hpost⟩
  rw [show program.start=.first wordProgram.start from rfl]
  simpa only [Nat.add_sub_of_le ht,program,WordConfig.mapState] using hp

theorem program_finite : Finite (Control program) := by infer_instance

end QuartetApprox.TreeWordPredictOrder
