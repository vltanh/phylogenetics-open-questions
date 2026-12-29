module
public import QuartetApprox.MinCutWordGlobalSelect
@[expose] public section
namespace QuartetApprox.MinCut.Word.Global
open WordProgram

def Progress {n : Nat} (c : Flow.Capacity (Fin n)) (s : Fin n) (k : Nat) (r : RegisterFile 39) : Prop :=
  ∃ best : Option (Pick n),(match best with | none => k≤1 | some p => 1<k ∧ Good c s k p) ∧ BestWords best r

theorem Progress.update {n : Nat} (c : Flow.Capacity (Fin n)) (s : Fin n) (k : Nat) (r : RegisterFile 39)
    (i : Fin 40) (word : List Bool) (h32 : i≠32) (h33 : i≠33) (h34 : i≠34)
    (progress : Progress c s k r) : Progress c s k (Function.update r i word) := by
  obtain ⟨best,hgood,hwords⟩ := progress
  refine ⟨best,hgood,?_⟩
  cases best with
  | none => simpa only [BestWords,Function.update_of_ne (Ne.symm h34)] using hwords
  | some p =>
    simpa only [BestWords,Function.update_of_ne (Ne.symm h34),Function.update_of_ne (Ne.symm h32),
      Function.update_of_ne (Ne.symm h33)] using hwords

theorem selected_good {n : Nat} (c : Flow.Capacity (Fin n)) (s t : Fin n) (k : Nat)
    (index : t.val=k) (nonzero : 0<t.val) (old : Option (Pick n)) (next : Pick n)
    (prior : match old with | none => k≤1 | some p => 1<k ∧ Good c s k p)
    (candidate : Candidate c s t next) : 1<k+1 ∧ Good c s (k+1) (chosen old next) := by
  refine ⟨by omega,?_⟩
  cases old with
  | none => exact first_good c s t k prior index nonzero next candidate
  | some old =>
    by_cases improve : next.value<old.value
    · simpa only [chosen,ite_eq_left improve] using replace_good c s t k index old next prior.2 candidate improve.le
    · simpa only [chosen,ite_eq_right improve] using keep_good c s t k index old next prior.2 candidate (by omega)

def flowSlots : Fin 32 → Fin 40 := Fin.castLE (by decide)
theorem flowSlots_injective : Function.Injective flowSlots := by
  intro i j h
  exact Fin.ext (congrArg (fun k : Fin 40 => k.val) h)
def terminalProgram := MaxFlow.program.mapRegisters flowSlots
def processProgram := sequence terminalProgram selectProgram
def bodyProgram := branch (WordTest.program (24 : Fin 40))
  (fun q => chooseProgram processProgram (haltProgram 39) (q == .nonempty))
def bodyWrites : Finset (Fin 40) := MaxFlow.writes.image flowSlots∪selectWrites

end QuartetApprox.MinCut.Word.Global
