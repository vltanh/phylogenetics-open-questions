module
public import QuartetApprox.TreeWordInstallFetch
@[expose] public section
namespace QuartetApprox.TreeWordInstall.Copy
open WordProgram MinCut.Word
variable {K : Nat}

theorem runs_program (slot : Fin 3 → Fin (K+1)) (hi : Function.Injective slot)
    (file : RegisterFile K) (S : Nat) (size : WordBound S file) :
    (copyProgram slot).Runs (10*(S+1)) file (fun out => out (slot 1)=file (slot 0) ∧ out (slot 2)=[] ∧
      WordBound S out ∧ ∀ j,j≠slot 1 → j≠slot 2 → out j=file j) := by
  have he := copyProgram_eval slot hi file
  have value := copyRegisters_target slot file
  have temp : copyRegisters slot file (slot 2)=[] := by
    simp [copyRegisters,hi.eq_iff]
  have frame : ∀ j,j≠slot 1 → j≠slot 2 → copyRegisters slot file j=file j := by
    intro j h1 h2
    simp only [copyRegisters,Function.update_of_ne h1,Function.update_of_ne h2]
  have bound := AugmentMatrix.copy_bound slot file S size
  have run : (copyProgram slot).Runs ((file (slot 1)).length+(file (slot 2)).length+7*(file (slot 0)).length+10) file
      (fun out => out (slot 1)=file (slot 0) ∧ out (slot 2)=[] ∧ WordBound S out ∧
        ∀ j,j≠slot 1 → j≠slot 2 → out j=file j) := ⟨_,he,value,temp,bound,frame⟩
  have h0 := size (slot 0)
  have h1 := size (slot 1)
  have h2 := size (slot 2)
  exact run.mono (by omega)

end QuartetApprox.TreeWordInstall.Copy
