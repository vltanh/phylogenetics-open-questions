module
public import QuartetApprox.MinCutWordCount
public import QuartetApprox.MinCutWordInitializeRepeatRun
public import QuartetApprox.MinCutWordAugmentRead
@[expose] public section
namespace QuartetApprox.MinCut.Word.LocalParse
open WordProgram

namespace DoubleCount
inductive State where | read | first | second | halt
  deriving DecidableEq
instance : Fintype State := ⟨{.read,.first,.second,.halt},by intro q; cases q <;> simp⟩

/-- Every literal input bit is popped once and emits two unary bits. -/
def program : WordProgram 1 State where
  start := .read
  code q := match q with
    | .read => .pop 0 .halt .first .first
    | .first => .push 1 true .second
    | .second => .push 1 true .read
    | .halt => .halt

theorem eval_bits (bits acc : List Bool) :
    program.eval (3*bits.length+2) ⟨.read,![bits,acc]⟩=
      some ⟨.halt,![[],List.replicate (2*bits.length) true++acc]⟩ := by
  induction bits generalizing acc with
  | nil => simp [eval,step,program]
  | cons b bits ih =>
    rw [show 3*(b::bits).length+2=(3*bits.length+2)+3 by simp; omega]
    have hs : program.eval ((3*bits.length+2)+3) ⟨.read,![b::bits,acc]⟩=
        program.eval (3*bits.length+2) ⟨.read,![bits,true::true::acc]⟩ := by
      cases b <;> simp [eval,step,program]
    rw [hs,ih]
    have count : 2*(b::bits).length=2*bits.length+2 := by simp; omega
    rw [count,List.replicate_add]
    simp [List.append_assoc]

end DoubleCount

def counted {K : Nat} (slot : Fin 2 → Fin (K+1)) (out : List Bool) (r : RegisterFile K) :=
  Function.update (Function.update r (slot 0) []) (slot 1) out

/-- Framing for a checked two-register counter. The concrete counting
programs below supply the full execution equality used here. -/
theorem counter_saved {K : Nat} {Q : Type} (P : WordProgram 1 Q) (terminal : Q)
    (slot : Fin 2 → Fin (K+1)) (hi : Function.Injective slot) (input out : List Bool) (fuel B : Nat)
    (exec : P.eval fuel ⟨P.start,![input,[]]⟩=some ⟨terminal,![[],out]⟩)
    (r : RegisterFile K) (source : r (slot 0)=input) (empty : r (slot 1)=[])
    (small : WordBound B r) (size : out.length≤B) :
    (P.mapRegisters slot).Runs fuel r (fun final => final (slot 0)=[] ∧ final (slot 1)=out ∧
      (∀ j,j≠slot 0 → j≠slot 1 → final j=r j) ∧ WordBound B final) := by
  have hs : (![input,[]] : RegisterFile 1)=(fun i => r (slot i)) := by
    funext i
    fin_cases i
    · exact source.symm
    · exact empty.symm
  have embedded : Function.extend slot ![input,[]] r=r := by rw [hs]; exact extend_registerFile_self slot hi r
  have output : Function.extend slot ![[],out] r=counted slot out r := by
    have hv : (![[],out] : RegisterFile 1)=Function.update (Function.update ![input,[]] 0 []) 1 out := by
      funext i; fin_cases i <;> simp
    rw [hv,← update_extend_registers slot hi,← update_extend_registers slot hi,embedded]
    rfl
  have hp := eval_mapRegisters P slot hi r fuel ⟨P.start,![input,[]]⟩
  rw [exec,Option.map_some] at hp
  refine ⟨⟨terminal,counted slot out r⟩,?_,?_,?_,?_,?_⟩
  · simpa only [WordProgram.mapRegisters,WordConfig.mapRegisters,embedded,output] using hp
  · simp only [counted,Function.update_of_ne (hi.ne (show (0 : Fin 2)≠1 by decide)),Function.update_self]
  · exact Function.update_self _ _ _
  · intro j h0 h1
    simp only [counted,Function.update_of_ne h0,Function.update_of_ne h1]
  · exact (small.update _ _ _ [] (by simp)).update _ _ _ out size

theorem words_counted {K : Nat} (slot : Fin 2 → Fin (K+1)) (hi : Function.Injective slot)
    (words : List (List Bool)) (B : Nat) (r : RegisterFile K) (source : r (slot 0)=encodeWords words)
    (empty : r (slot 1)=[]) (small : WordBound B r) :
    (Count.program.mapRegisters slot).Runs (2*(encodeWords words).length+2) r (fun final =>
      final (slot 0)=[] ∧ final (slot 1)=List.replicate words.length true ∧
      (∀ j,j≠slot 0 → j≠slot 1 → final j=r j) ∧ WordBound B final) := by
  have bound : words.length≤B := by
    have h := encodeWords_length_ge words
    have hsource := small (slot 0)
    rw [source] at hsource
    exact h.trans hsource
  exact counter_saved Count.program .halt slot hi _ _ _ B (Count.eval_words_linear words) r source empty small (by simpa using bound)

theorem bits_counted {K : Nat} (slot : Fin 2 → Fin (K+1)) (hi : Function.Injective slot)
    (bits : List Bool) (B : Nat) (r : RegisterFile K) (source : r (slot 0)=bits)
    (empty : r (slot 1)=[]) (small : WordBound B r) (size : 2*bits.length≤B) :
    (DoubleCount.program.mapRegisters slot).Runs (3*bits.length+2) r (fun final =>
      final (slot 0)=[] ∧ final (slot 1)=List.replicate (2*bits.length) true ∧
      (∀ j,j≠slot 0 → j≠slot 1 → final j=r j) ∧ WordBound B final) := by
  have he := DoubleCount.eval_bits bits []
  simp only [List.append_nil] at he
  exact counter_saved DoubleCount.program .halt slot hi _ _ _ B he r source empty small (by simpa using size)

end QuartetApprox.MinCut.Word.LocalParse
