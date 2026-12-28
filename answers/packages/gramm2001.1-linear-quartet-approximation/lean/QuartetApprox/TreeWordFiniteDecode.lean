module
public import QuartetApprox.TreeWordRequestPack
@[expose] public section
namespace QuartetApprox
set_option maxRecDepth 4000

inductive TreeWordFiniteDecodeState (k : Nat) where
  | read (count : Fin (k+1))
  | done (value : Fin (k+1))
  | overflow
  deriving DecidableEq
instance (k : Nat) : Fintype (TreeWordFiniteDecodeState k) where
  elems := ((Finset.univ : Finset (Fin (k+1))).image .read) ∪
    ((Finset.univ : Finset (Fin (k+1))).image .done) ∪ {.overflow}
  complete q := by
    cases q with
    | read i => exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩))
    | done i => exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩))
    | overflow => exact Finset.mem_union_right _ (Finset.mem_singleton_self _)

namespace TreeWordFiniteDecode
open WordProgram
open TreeWordRelabel (unary unary_zero unary_succ)
variable {K : Nat}

/-- Read a genuine unary word into bounded finite control. The bound k is
a fixed algorithm parameter, and never an input-dependent controller. -/
def program (k : Nat) (register : Fin (K+1)) : WordProgram K (TreeWordFiniteDecodeState k) where
  start := .read 0
  code q := match q with
    | .read count => .pop register (.done count) .overflow
        (if h : count.val<k then .read ⟨count.val+1,by omega⟩ else .overflow)
    | .done _ | .overflow => .halt

theorem read_eval (k : Nat) (register : Fin (K+1)) (count : Fin (k+1))
    (remaining : Nat) (bounded : count.val+remaining≤k) (r : RegisterFile K)
    (input : r register=unary remaining) (future : Nat) :
    (program k register).eval (remaining+1+future) ⟨.read count,r⟩=
      (program k register).eval future ⟨.done ⟨count.val+remaining,by omega⟩,Function.update r register []⟩ := by
  induction remaining generalizing count r with
  | zero =>
    have hr : Function.update r register []=r := by rw [← unary_zero,← input,Function.update_eq_self]
    have hcount : (⟨count.val+0,by simpa using count.isLt⟩ : Fin (k+1))=count := Fin.ext (by simp)
    rw [show 0+1+future=future+1 by omega,hcount]
    simp [eval,step,program,input,unary_zero,hr]
  | succ remaining ih =>
    have hless : count.val<k := by omega
    let next : Fin (k+1) := ⟨count.val+1,by omega⟩
    let r' := Function.update r register (unary remaining)
    have hb : next.val+remaining≤k := by dsimp [next]; omega
    have hstep : (program k register).eval ((remaining+1+future)+1) ⟨.read count,r⟩=
        (program k register).eval (remaining+1+future) ⟨.read next,r'⟩ := by
      simp [eval,step,program,input,unary_succ,hless,next,r']
    rw [show (remaining+1)+1+future=(remaining+1+future)+1 by omega,hstep,ih next hb r' (by simp [r'])]
    have hcount : (⟨next.val+remaining,by omega⟩ : Fin (k+1))=
        ⟨count.val+(remaining+1),by omega⟩ := Fin.ext (by dsimp [next]; omega)
    rw [hcount]
    simp only [r',Function.update_idem]

/-- Exact decoding, scratch-word cleanup and a linear genuine word clock. -/
theorem eval_decode (k : Nat) (register : Fin (K+1)) (value : Fin (k+1)) (r : RegisterFile K)
    (input : r register=unary value.val) :
    (program k register).eval (value.val+2) ⟨(program k register).start,r⟩=
      some ⟨.done value,Function.update r register []⟩ := by
  rw [show value.val+2=value.val+1+1 by omega]
  have h := read_eval k register 0 value.val (by simpa using Nat.le_of_lt_succ value.isLt) r input 1
  have hvalue : (⟨(0 : Fin (k+1)).val+value.val,by simpa using value.isLt⟩ : Fin (k+1))=value := Fin.ext (by simp)
  rw [hvalue] at h
  simpa only [eval,step,program] using h

end TreeWordFiniteDecode
end QuartetApprox
