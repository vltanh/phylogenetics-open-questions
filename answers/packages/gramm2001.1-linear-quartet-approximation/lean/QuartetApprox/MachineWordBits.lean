module
public import QuartetApprox.MachineWordSimple
@[expose] public section
namespace QuartetApprox

namespace WordDrop
open WordProgram
variable {K : Nat}

def program (i : Fin (K+1)) : WordProgram K Bool where
  start := false
  code q := if q then .halt else .pop i true true true

theorem eval_drop (i : Fin (K+1)) (r : RegisterFile K) :
    (program i).eval 2 ⟨false,r⟩=some ⟨true,Function.update r i (r i).tail⟩ := by
  cases hr : r i with
  | nil =>
    have hu : Function.update r i []=r := by simpa only [hr] using Function.update_eq_self i r
    simp [eval,step,program,hr,hu]
  | cons b bs => cases b <;> simp [eval,step,program,hr]

end WordDrop

namespace WordPush
open WordProgram
variable {K : Nat}

def program (i : Fin (K+1)) (b : Bool) : WordProgram K Bool where
  start := false
  code q := if q then .halt else .push i b true

theorem eval_push (i : Fin (K+1)) (b : Bool) (r : RegisterFile K) :
    (program i b).eval 2 ⟨false,r⟩=some ⟨true,Function.update r i (b::r i)⟩ := rfl

end WordPush
end QuartetApprox
