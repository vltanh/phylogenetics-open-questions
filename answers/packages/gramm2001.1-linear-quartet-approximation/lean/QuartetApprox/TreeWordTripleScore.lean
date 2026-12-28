module
public import QuartetApprox.TreeWordTripleLoops
@[expose] public section
namespace QuartetApprox.TreeWordTripleScore
open WordProgram
open TreeWordRelabel (unary)
open TreeWordScoreGuard (Registers)
set_option maxRecDepth 4000
set_option synthInstance.maxSize 10000

def headerSlots : Fin 2 → Fin 32 := ![18,19]
def header := TreeWordLeaf.program.mapRegisters headerSlots
def afterClear := sequence (clearProgram (20 : Fin 32)) header
def setup := sequence (clearProgram (19 : Fin 32)) afterClear
def program := sequence setup TreeWordTripleLoops.program

def setupRegisters (n : Nat) (data : Profile) (r : Registers) : Registers :=
  Function.update (Function.update (Function.update r 20 [])
    18 (tagStream ((choose 3 (List.range n)).map data))) 19 (unary n)

def setupClock (n : Nat) (r : Registers) : Nat := (r 19).length+(r 20).length+2*n+8

theorem eval_setup (n : Nat) (data : Profile) (r : Registers) (input : r 18=inputCode 3 n data) :
    setup.eval (setupClock n r) ⟨setup.start,r⟩=
      some ⟨.second (.second .halt),setupRegisters n data r⟩ := by
  let r1 := Function.update r (19 : Fin 32) []
  let r2 := Function.update r1 (20 : Fin 32) []
  have hclear := eval_clearProgram (19 : Fin 32) r
  have hclearScore : (clearProgram (20 : Fin 32)).eval ((r 20).length+2) ⟨false,r1⟩=
      some ⟨true,r2⟩ := by simpa [r1] using eval_clearProgram (20 : Fin 32) r1
  have hhead := TreeWordLeaf.eval_read_saved headerSlots (by decide) r2 n
    (tagStream ((choose 3 (List.range n)).map data)) (by
      simpa [headerSlots,r2,r1,Function.update,inputCode_tagStream,unary] using input) (by
      simp [headerSlots,r2,r1,Function.update])
  have hfinal : Function.update (Function.update r2 (headerSlots 0)
      (tagStream ((choose 3 (List.range n)).map data))) (headerSlots 1) (unary n)=setupRegisters n data r := by
    funext j
    by_cases hj19 : j=19
    · subst j; simp [setupRegisters,headerSlots,Function.update]
    by_cases hj20 : j=20
    · subst j; simp [setupRegisters,headerSlots,r2,Function.update]
    by_cases hj18 : j=18
    · subst j; simp [setupRegisters,headerSlots,Function.update]
    simp [setupRegisters,headerSlots,r2,r1,Function.update,hj18,hj19,hj20]
  rw [hfinal] at hhead
  have hafter := sequence_eval (clearProgram (20 : Fin 32)) header _ _ _ _ _ hclearScore hhead
  have hall := sequence_eval (clearProgram (19 : Fin 32)) afterClear _ _ _ _ _ hclear hafter
  have hclock : (r 19).length+2+((r 20).length+2+(2*n+2)+1)+1=setupClock n r := by unfold setupClock; omega
  rw [hclock] at hall
  rw [show setup.start=.first false from rfl]
  simpa only [WordConfig.mapState,setup] using hall

theorem setup_small (n S : Nat) (data : Profile) (r : Registers) (nS : n≤ S)
    (h : StreamSmall S (18 : Fin 32) 20 r) : StreamSmall S (18 : Fin 32) 20 (setupRegisters n data r) := by
  intro j hj18 hj20
  by_cases hj19 : j=19
  · subst j; simp [setupRegisters,unary]; exact nS
  · simpa only [setupRegisters,Function.update_of_ne hj18,Function.update_of_ne hj19,
      Function.update_of_ne hj20] using h j hj18 hj20

theorem setup_clean (n : Nat) (data : Profile) (t : Tree Nat) (r : Registers)
    (h : TreeWordScoreLoops.Setup t r) : TreeWordScoreLoops.Setup t (setupRegisters n data r) := by
  apply TreeWordScoreLoops.Setup.frame t r _ ({18,19,20} : Finset (Fin 32)) h (by decide)
  intro j hj
  have hh : j≠18 ∧ j≠19 ∧ j≠20 := by
    simpa only [Finset.mem_insert,Finset.mem_singleton,not_or] using hj
  simp only [setupRegisters,Function.update_of_ne hh.1,Function.update_of_ne hh.2.1,
    Function.update_of_ne hh.2.2]

def clock (S : Nat) : Nat := 2500*(S+1)^6

theorem program_finite : Finite (Control program) := by infer_instance

/-- Exact original rooted-profile scorer with literal inputCode parsing,
genuine finite word instructions, and a proved polynomial clock. -/
theorem score_runs_full (n S : Nat) (data : Profile) (t : Tree Nat) (valid : onLabels n t)
    (nS : n≤ S) (size : (outputCode t).length≤ S) (r : Registers)
    (input : r 18=inputCode 3 n data) (setup : TreeWordScoreLoops.Setup t r)
    (small : StreamSmall S (18 : Fin 32) 20 r) (oldScore : (r 20).length≤ S) :
    program.Runs (clock S) r
      (fun final => TreeWordScoreLoops.Setup t final ∧ StreamSmall S (18 : Fin 32) 20 final ∧
        final 18=[] ∧ final 20=unary (score 3 n data t)) := by
  have hsetup := eval_setup n data r input
  have hloop := TreeWordTripleLoops.score_runs n S t valid nS size data (setupRegisters n data r)
    (setup_clean n data t r setup) (setup_small n S data r nS small) (by simp [setupRegisters])
    (by simp [setupRegisters,Function.update])
  obtain ⟨final,he,hpost⟩ := hloop
  have hall := sequence_eval TreeWordTripleScore.setup TreeWordTripleLoops.program _ _ _ _ _ hsetup he
  have hresult : program.Runs (setupClock n r+TreeWordTripleLoops.allClock S+1) r
      (fun final => TreeWordScoreLoops.Setup t final ∧ StreamSmall S (18 : Fin 32) 20 final ∧
        final 18=[] ∧ final 20=unary (score 3 n data t)) := by
    refine ⟨final.mapState .second,?_,hpost.2.2.1,hpost.2.1,hpost.2.2.2.1,?_⟩
    · rw [show program.start=.first TreeWordTripleScore.setup.start from rfl]
      simpa only [WordConfig.mapState,program] using hall
    · simpa [setupRegisters,Function.update,WordConfig.mapState] using hpost.2.2.2.2
  exact hresult.mono (by
    have h19 := small 19 (by decide) (by decide)
    have hloops := TreeWordTripleLoops.allClock_polynomial S
    have hpower : S+1≤ (S+1)^6 := by nlinarith [Nat.zero_le (S^2),Nat.zero_le (S^3),Nat.zero_le (S^4),Nat.zero_le (S^5),Nat.zero_le (S^6),Nat.zero_le (S^7)]
    dsimp only [clock,setupClock]
    nlinarith)

theorem score_runs (n S : Nat) (data : Profile) (t : Tree Nat) (valid : onLabels n t)
    (nS : n≤ S) (size : (outputCode t).length≤ S) (r : Registers)
    (input : r 18=inputCode 3 n data) (setup : TreeWordScoreLoops.Setup t r)
    (small : StreamSmall S (18 : Fin 32) 20 r) (oldScore : (r 20).length≤ S) :
    program.Runs (clock S) r
      (fun final => TreeWordScoreLoops.Setup t final ∧ final 18=[] ∧ final 20=unary (score 3 n data t)) := by
  exact (score_runs_full n S data t valid nS size r input setup small oldScore).post
    (fun _ h => ⟨h.1,h.2.2.1,h.2.2.2⟩)

theorem score_runs_saved {K : Nat} (slot : Fin 32 → Fin (K+1)) (hi : Function.Injective slot)
    (n S : Nat) (data : Profile) (t : Tree Nat) (valid : onLabels n t)
    (nS : n≤ S) (size : (outputCode t).length≤ S) (r : RegisterFile K)
    (input : r (slot 18)=inputCode 3 n data)
    (setup : TreeWordScoreLoops.Setup t (fun i => r (slot i)))
    (small : StreamSmall S (18 : Fin 32) 20 (fun i => r (slot i)))
    (oldScore : (r (slot 20)).length≤ S) :
    (program.mapRegisters slot).Runs (clock S) r (fun final =>
      TreeWordScoreLoops.Setup t (fun i => final (slot i)) ∧
      StreamSmall S (18 : Fin 32) 20 (fun i => final (slot i)) ∧
      final (slot 18)=[] ∧ final (slot 20)=unary (score 3 n data t) ∧
      ∀ j : Fin (K+1),(¬∃ i,slot i=j) → final j=r j) := by
  let smallFile : Registers := fun i => r (slot i)
  obtain ⟨final,he,hpost⟩ := score_runs_full n S data t valid nS size smallFile input setup small oldScore
  have hembed : Function.extend slot smallFile r=r := extend_registerFile_self slot hi r
  have hrestrict : (fun i => Function.extend slot final.registers r (slot i))=final.registers := by
    funext i
    exact hi.extend_apply final.registers r i
  have hh := eval_mapRegisters program slot hi r (clock S) ⟨program.start,smallFile⟩
  rw [he,Option.map_some] at hh
  refine ⟨final.mapRegisters slot r,?_,?_,?_,?_,?_,?_⟩
  · simpa only [WordProgram.mapRegisters,WordConfig.mapRegisters,hembed] using hh
  · simpa only [WordConfig.mapRegisters,hrestrict] using hpost.1
  · simpa only [WordConfig.mapRegisters,hrestrict] using hpost.2.1
  · simpa only [WordConfig.mapRegisters,hi.extend_apply] using hpost.2.2.1
  · simpa only [WordConfig.mapRegisters,hi.extend_apply] using hpost.2.2.2
  · intro j hj
    exact Function.extend_apply' final.registers r j hj

end QuartetApprox.TreeWordTripleScore
