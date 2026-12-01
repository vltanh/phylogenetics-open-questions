module
public import QuartetApprox.TreeWordAnchorLoop
@[expose] public section
namespace QuartetApprox.TreeWordAnchor
open WordProgram
open TreeWordRelabel (unary)
set_option maxRecDepth 4000
set_option synthInstance.maxSize 10000

def saveSlots : Fin 3 → Fin 66 := ![0,34,37]
def headerSlots : Fin 2 → Fin 66 := ![0,35]
def saveInput := copyProgram saveSlots
def parseHeader := TreeWordLeaf.program.mapRegisters headerSlots
def afterSave := sequence parseHeader (clearProgram (0 : Fin 66))
def setup := sequence saveInput afterSave

def seedFile (n : Nat) (data : Profile) : Registers :=
  fun j => if j=34 then inputCode 4 n data else if j=35 then unary n else []

theorem seed_ready (n : Nat) (data : Profile) : Ready n (seedFile n data) := by
  refine ⟨?_,?_,?_⟩
  · intro i hi
    have hir := (Finset.mem_erase.mp hi).2
    have hval : i.val≤16 := by
      simp only [TreeWordScoreLoops.setupReads,Finset.mem_filter,Finset.mem_univ,true_and] at hir
      rcases hir with he | he
      · subst i; decide
      · exact he.2
    have h34 : scoreSlots i≠34 := by intro he; have := congrArg (fun j : Fin 66 => j.val) he; dsimp [scoreSlots] at this; omega
    have h35 : scoreSlots i≠35 := by intro he; have := congrArg (fun j : Fin 66 => j.val) he; dsimp [scoreSlots] at this; omega
    simp [seedFile,h34,h35]
  · intro i hi0 hi2 hi3
    fin_cases i <;> simp_all [seedFile,candidateSlots,AnchorCandidateMachine.inputSlots]
  · simp [seedFile]

theorem seed_bound (n S : Nat) (data : Profile) (inputSize : (inputCode 4 n data).length≤ S) :
    WordBound S (seedFile n data) := by
  have hn := (inputCode_n_le n data).trans inputSize
  intro j
  by_cases h34 : j=34
  · subst j; simpa [seedFile] using inputSize
  by_cases h35 : j=35
  · subst j; simpa [seedFile,unary] using hn
  · simp [seedFile,h34,h35]

theorem setup_runs (n S : Nat) (data : Profile) (inputSize : (inputCode 4 n data).length≤ S) :
    setup.Runs (20*(S+1)) (initialRegisters (inputCode 4 n data))
      (fun final => final=seedFile n data) := by
  let input := inputCode 4 n data
  let r0 : Registers := initialRegisters input
  let r1 := copyRegisters saveSlots r0
  have hsave := copyProgram_eval saveSlots (by decide) r0
  have hheader := TreeWordLeaf.eval_read_saved headerSlots (by decide) r1 n
    (tagStream ((choose 4 (List.range n)).map data)) (by
      simp [r1,copyRegisters,saveSlots,r0,initialRegisters,input,inputCode_tagStream,headerSlots,unary]) (by
      simp [r1,copyRegisters,saveSlots,r0,initialRegisters,headerSlots,Function.update])
  let r2 := Function.update (Function.update r1 (headerSlots 0)
    (tagStream ((choose 4 (List.range n)).map data))) (headerSlots 1) (unary n)
  have hclear : (clearProgram (0 : Fin 66)).eval ((tagStream ((choose 4 (List.range n)).map data)).length+2)
      ⟨false,r2⟩=some ⟨true,Function.update r2 0 []⟩ := by
    simpa only [r2,headerSlots,Matrix.cons_val_zero,Matrix.cons_val_one,
      Function.update_self,Function.update_of_ne (show (0 : Fin 66)≠35 by decide)] using
      eval_clearProgram (0 : Fin 66) r2
  have hseed : Function.update r2 (0 : Fin 66) []=seedFile n data := by
    funext j
    by_cases h34 : j=34
    · subst j; simp [r2,r1,r0,copyRegisters,saveSlots,headerSlots,initialRegisters,seedFile,Function.update,input]
    by_cases h35 : j=35
    · subst j; simp [r2,r1,r0,copyRegisters,saveSlots,headerSlots,initialRegisters,seedFile,Function.update]
    by_cases h0 : j=0
    · subst j; simp [seedFile,Function.update]
    by_cases h37 : j=37
    · subst j; simp [r2,r1,r0,copyRegisters,saveSlots,headerSlots,initialRegisters,seedFile,Function.update]
    simp [r2,r1,r0,copyRegisters,saveSlots,headerSlots,initialRegisters,seedFile,Function.update,h0,h34,h35,h37]
  rw [hseed] at hclear
  have hlast := sequence_eval parseHeader (clearProgram (0 : Fin 66)) _ _ _ _ _ hheader hclear
  have hall := sequence_eval saveInput afterSave _ _ _ _ _ hsave hlast
  have hrun : setup.Runs ((r0 (saveSlots 1)).length+(r0 (saveSlots 2)).length+7*(r0 (saveSlots 0)).length+10+
      ((2*n+2)+((tagStream ((choose 4 (List.range n)).map data)).length+2)+1)+1) r0
      (fun final => final=seedFile n data) := by
    refine ⟨⟨.second (.second true),seedFile n data⟩,?_,rfl⟩
    rw [show setup.start=.first saveInput.start from rfl]
    simpa only [setup,saveInput,WordConfig.mapState] using hall
  exact hrun.mono (by
    have hn := (inputCode_n_le n data).trans inputSize
    have hlen := inputCode_length_tagStream 4 n data
    simp only [r0,initialRegisters,saveSlots,Matrix.cons_val,Matrix.cons_val_zero,Matrix.cons_val_one,
      ite_true,ite_false,Fin.reduceEq,List.length_nil,input]
    rw [tagStream_length,List.length_map]
    omega)

theorem init_ready_safe :
    (∀ j∈readyReads,j≠initTreeSlots 1 ∧ j≠initTreeSlots 2) ∧
    (∀ j∈readyReads,j≠initScoreSlots 1 ∧ j≠initScoreSlots 2) := by decide
theorem init_protected_safe :
    (∀ j∈bodyProtected,j≠initTreeSlots 1 ∧ j≠initTreeSlots 2) ∧
    (∀ j∈bodyProtected,j≠initScoreSlots 1 ∧ j≠initScoreSlots 2) := by decide

theorem initialize_runs (n S : Nat) (r : Registers) (ready : Ready n r) (bound : WordBound S r) :
    initializeBest.Runs (20*(S+1)+1) r (fun final =>
      final 32=r 15 ∧ final 33=r 20 ∧ Ready n final ∧ WordBound S final ∧
      ∀ j∈bodyProtected,final j=r j) := by
  obtain ⟨first,hfirst,hp⟩ := copy_runs initTreeSlots copySlots_injective.2.2.1 S r bound
  have hreadyFirst : Ready n first.registers := by
    rw [hp.1]
    exact Ready.copy n r ready initTreeSlots init_ready_safe.1
  obtain ⟨second,hsecond,hq⟩ := copy_runs initScoreSlots copySlots_injective.2.2.2.1 S first.registers hp.2
  have hreadySecond : Ready n second.registers := by
    rw [hq.1]
    exact Ready.copy n first.registers hreadyFirst initScoreSlots init_ready_safe.2
  have htree : second.registers 32=r 15 := by
    simp [hq.1,hp.1,copyRegisters,initTreeSlots,initScoreSlots,Function.update]
  have hscore : second.registers 33=r 20 := by
    simp [hq.1,hp.1,copyRegisters,initTreeSlots,initScoreSlots,Function.update]
  have hall := sequence_eval (copyProgram initTreeSlots) (copyProgram initScoreSlots) _ _ first _ second hfirst hsecond
  refine ⟨⟨.second second.state,second.registers⟩,?_,htree,hscore,hreadySecond,hq.2,?_⟩
  · rw [show initializeBest.start=.first (copyProgram initTreeSlots).start from rfl]
    simpa only [initializeBest,show 10*(S+1)+10*(S+1)+1=20*(S+1)+1 by omega,WordConfig.mapState] using hall
  · intro j hj
    rw [hq.1,hp.1]
    exact (copyRegisters_frame initScoreSlots _ j (init_protected_safe.2 j hj).1 (init_protected_safe.2 j hj).2).trans
      (copyRegisters_frame initTreeSlots _ j (init_protected_safe.1 j hj).1 (init_protected_safe.1 j hj).2)

end QuartetApprox.TreeWordAnchor
