module
public import QuartetApprox.TreeWordInstallCopy
public import QuartetApprox.TreeWordInstallBuildFork
public import QuartetApprox.TreeWordInstallBounds
@[expose] public section
namespace QuartetApprox.TreeWordInstall.Node
open WordProgram MinCut.Word

def keep (j : Fin 16) : Prop := j=0 ∨ j=1 ∨ j=2 ∨ j=14
def Saved (file out : RegisterFile 15) : Prop := ∀ j,keep j → out j=file j

theorem Saved.refl (file : RegisterFile 15) : Saved file file := fun _ _ => rfl

theorem Saved.trans {a b c : RegisterFile 15} (hab : Saved a b) (hbc : Saved b c) : Saved a c :=
  fun j hj => (hbc j hj).trans (hab j hj)

def plugSlots : Fin 5 → Fin 16 := ![3,4,5,6,7]
def copySlots : Fin 3 → Fin 16 := ![3,4,12]
theorem plugSlots_injective : Function.Injective plugSlots := by decide
theorem copySlots_injective : Function.Injective copySlots := by decide

def program (index : Nat) := sequence (Fetch.program 1 index)
  (sequence (Plug.program.mapRegisters plugSlots) (copyProgram copySlots))

set_option maxHeartbeats 3000000 in
theorem runs_program (before after : List (List Bool)) (t below : Tree Nat)
    (file : RegisterFile 15) (S : Nat) (size : WordBound S file)
    (input : file 2=encodeWords (before++outputCode t::after)) (lower : file 4=outputCode below)
    (indexBound : before.length≤S) (space : (outputCode (plug below t)).length≤S) :
    (program before.length).Runs (100*(S+1)^2) file (fun out => out 4=outputCode (plug below t) ∧
      WordBound S out ∧ Saved file out) := by
  have run : (program before.length).Runs (45*(S+1)+(35*(S+1)^2+10*(S+1)+1)+1) file
      (fun out => out 4=outputCode (plug below t) ∧ WordBound S out ∧ Saved file out) := by
    apply runs_sequence (Fetch.program 1 before.length) _ (45*(S+1)) (35*(S+1)^2+10*(S+1)+1)
    apply (Fetch.runs_program 1 before after (outputCode t) file S size input indexBound).post
    intro first hf
    have firstLower : first (plugSlots 1)=outputCode below := by
      exact (hf.2.2 4 (by decide)).trans lower
    have firstSource : first (plugSlots 0)=outputCode t := hf.1
    have firstSaved : Saved file first := by
      intro j hj
      exact hf.2.2 j (by rcases hj with rfl|rfl|rfl|rfl <;> decide)
    apply runs_sequence (Plug.program.mapRegisters plugSlots) (copyProgram copySlots) (35*(S+1)^2) (10*(S+1))
    apply (Plug.runs_saved plugSlots plugSlots_injective below t first S hf.2.1 firstSource firstLower space).post
    intro second hs
    have secondSaved : Saved first second := by
      intro j hj
      exact hs.2.2.2 j (by rcases hj with rfl|rfl|rfl|rfl <;> decide)
    apply (Copy.runs_program copySlots copySlots_injective second S hs.2.2.1).post
    intro out hc
    have outSaved : Saved second out := by
      intro j hj
      exact hc.2.2.2 j (by rcases hj with rfl|rfl|rfl|rfl <;> decide)
        (by rcases hj with rfl|rfl|rfl|rfl <;> decide)
    exact ⟨hc.1.trans hs.1,hc.2.2.1,(firstSaved.trans secondSaved).trans outSaved⟩
  exact run.mono (by nlinarith)

theorem program_finite (index : Nat) : Finite (Control (program index)) := by infer_instance

end QuartetApprox.TreeWordInstall.Node
