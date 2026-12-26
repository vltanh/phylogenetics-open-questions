module
public import QuartetApprox.MinCutWordInitializeData
@[expose] public section
namespace QuartetApprox.MinCut.Word.InitializeMatrix
open WordProgram

def rowSlots : Fin 7 → Fin 9 := ![1,0,4,5,6,7,8]
def reverseSlots : Fin 2 → Fin 9 := ![4,3]
def outerSlots : Fin 7 → Fin 9 := ![3,0,2,4,5,6,7]
theorem rowSlots_injective : Function.Injective rowSlots := by decide
theorem reverseSlots_injective : Function.Injective reverseSlots := by decide
theorem outerSlots_injective : Function.Injective outerSlots := by decide
def rowProgram := InitializeRepeat.program.mapRegisters rowSlots
def outerProgram := InitializeRepeat.program.mapRegisters outerSlots

/-- Construct the zero offset matrix from saved unary n/W. A literal
WordWrite loop builds one row, reverses it once, then copies that row
through a second literal WordWrite loop. -/
def program := sequence rowProgram (sequence (clearProgram (3 : Fin 9))
  (sequence (addProgram reverseSlots) outerProgram))

theorem program_runs (n W S : Nat) (storage : storageBound n W≤S) (r : RegisterFile 8)
    (small : WordBound S r) (count : r 0=List.replicate n true) (weight : r 1=List.replicate W true) :
    program.Runs (100*(S+1)^2) r (fun final => final 0=r 0 ∧ final 1=r 1 ∧
      final 2=flowArray W (fun _ _ : Fin n => 0) ∧ WordBound S final) := by
  obtain ⟨first,hfirst,hp⟩ := InitializeRepeat.program_runs_saved rowSlots rowSlots_injective n S
    (List.replicate W true) r (fun i => small (rowSlots i)) (by simpa [rowSlots] using weight) count
    (Initialize.zeroRow_size n W S storage)
  have b1 := InitializeRepeat.framed_bound rowSlots r first.registers S small hp.2.2.2.1 hp.2.2.2.2
  let cleared := Function.update first.registers (3 : Fin 9) []
  have hclear := eval_clearProgram (3 : Fin 9) first.registers
  have b2 : WordBound S cleared := WordBound.update S _ b1 3 [] (by simp)
  have hrow : cleared 4=Initialize.zeroRow n W := by
    simpa only [cleared,Function.update_of_ne (show (4 : Fin 9)≠3 by decide),rowSlots,Matrix.cons_val,Initialize.zeroRow] using hp.2.2.1
  have hempty : cleared 3=[] := Function.update_self _ _ _
  let moved := moveRegisters reverseSlots (Initialize.zeroRow n W) [] cleared
  have hmove := eval_move reverseSlots reverseSlots_injective (Initialize.zeroRow n W) [] cleared hrow hempty
  have b3 : WordBound S moved := by
    dsimp only [moved,moveRegisters]
    exact (b2.update _ _ _ [] (by simp)).update _ _ _ _ (by
      simpa using Initialize.zeroRow_size n W S storage)
  have moved0 : moved 0=r 0 := by
    simpa [moved,moveRegisters,reverseSlots,cleared,Function.update,rowSlots] using hp.2.1
  have moved1 : moved 1=r 1 := by
    simpa [moved,moveRegisters,reverseSlots,cleared,Function.update,rowSlots] using hp.1
  have moved3 : moved 3=(Initialize.zeroRow n W).reverse := by
    simp [moved,moveRegisters,reverseSlots]
  obtain ⟨last,hlast,hq⟩ := InitializeRepeat.program_runs_saved outerSlots outerSlots_injective n S
    (Initialize.zeroRow n W) moved (fun i => b3 (outerSlots i)) moved3 (moved0.trans count)
    (Initialize.zeroMatrix_size n W S storage)
  have b4 := InitializeRepeat.framed_bound outerSlots moved last.registers S b3 hq.2.2.2.1 hq.2.2.2.2
  have hlast := sequence_eval (addProgram reverseSlots) outerProgram _ _ _ _ _ hmove hlast
  have hmiddle := sequence_eval (clearProgram (3 : Fin 9)) (sequence (addProgram reverseSlots) outerProgram) _ _ _ _ _ hclear hlast
  have hall := sequence_eval rowProgram _ _ _ _ _ _ hfirst hmiddle
  let budget := 40*(S+1)^2+((first.registers 3).length+2+(2*(Initialize.zeroRow n W).length+2+40*(S+1)^2+1)+1)+1
  have hr : program.Runs budget r (fun final => final 0=r 0 ∧ final 1=r 1 ∧
      final 2=flowArray W (fun _ _ : Fin n => 0) ∧ WordBound S final) := by
    refine ⟨last.mapState (fun q => SequenceState.second (SequenceState.second (SequenceState.second q))),?_,?_,?_,?_,b4⟩
    · simpa only [program,rowProgram,budget,WordProgram.sequence,WordConfig.mapState] using hall
    · exact hq.2.1.trans moved0
    · exact (hq.2.2.2.2 1 (by decide)).trans moved1
    · exact hq.2.2.1.trans (Initialize.zeroMatrix_code n W)
  apply hr.mono
  have h3 := b1 3
  have hrow := Initialize.zeroRow_size n W S storage
  dsimp only [budget]
  nlinarith

theorem program_runs_saved {K : Nat} (slot : Fin 9 → Fin (K+1)) (hi : Function.Injective slot)
    (n W S : Nat) (storage : storageBound n W≤S) (r : RegisterFile K)
    (small : ∀ i : Fin 9,(r (slot i)).length≤S)
    (count : r (slot 0)=List.replicate n true) (weight : r (slot 1)=List.replicate W true) :
    (program.mapRegisters slot).Runs (100*(S+1)^2) r (fun final => final (slot 0)=r (slot 0) ∧
      final (slot 1)=r (slot 1) ∧ final (slot 2)=flowArray W (fun _ _ : Fin n => 0) ∧
      (∀ i : Fin 9,(final (slot i)).length≤S) ∧ ∀ j,(¬∃ i,slot i=j) → final j=r j) := by
  let localFile : RegisterFile 8 := fun i => r (slot i)
  obtain ⟨final,he,hpost⟩ := program_runs n W S storage localFile small count weight
  have hp := eval_mapRegisters program slot hi r (100*(S+1)^2) ⟨program.start,localFile⟩
  rw [he,Option.map_some] at hp
  have embedded : Function.extend slot localFile r=r := extend_registerFile_self slot hi r
  refine ⟨final.mapRegisters slot r,?_,?_,?_,?_,?_,?_⟩
  · simpa only [WordProgram.mapRegisters,WordConfig.mapRegisters,embedded] using hp
  · simpa only [WordConfig.mapRegisters,hi.extend_apply,localFile] using hpost.1
  · simpa only [WordConfig.mapRegisters,hi.extend_apply,localFile] using hpost.2.1
  · simpa only [WordConfig.mapRegisters,hi.extend_apply] using hpost.2.2.1
  · intro i
    simpa only [WordConfig.mapRegisters,hi.extend_apply] using hpost.2.2.2 i
  · intro j hj
    exact Function.extend_apply' final.registers r j hj

theorem program_finite : Finite (Control program) := by infer_instance

end QuartetApprox.MinCut.Word.InitializeMatrix
