module
public import QuartetApprox.MinCutWordEligible
public import QuartetApprox.MachineWordBranch
public import QuartetApprox.MachineWordGuard
@[expose] public section
namespace QuartetApprox.MinCut.Word
open WordProgram
variable {K : Nat}

def wordStatus (word : List Bool) : WordTestState := if word=[] then .empty else .nonempty

theorem eval_wordStatus (i : Fin (K+1)) (r : RegisterFile K) :
    (WordTest.program i).eval 3 ⟨.read,r⟩=some ⟨wordStatus (r i),r⟩ := by
  cases hw : r i with
  | nil =>
    have he := WordTest.eval_empty i r hw
    have hp := (WordTest.program i).eval_add_fuel 2 1 _ _ he
    simpa [wordStatus,hw] using hp
  | cons b bs => simpa [wordStatus,hw] using WordTest.eval_nonempty i r b bs hw

def gateSlots (slot : Fin 9 → Fin (K+1)) : Fin 7 → Fin (K+1) :=
  fun i => slot (![2,3,4,5,6,7,8] i)

theorem gateSlots_injective (slot : Fin 9 → Fin (K+1)) (hi : Function.Injective slot) :
    Function.Injective (gateSlots slot) := by
  apply hi.comp
  intro i j h
  fin_cases i <;> fin_cases j <;> simp_all

/-- Inspect source/destination path words and the actual residual capacity.
The finite terminal control records all three predicate values for a caller.
Every source word is preserved; there is no graph-oracle instruction. -/
def gateProgram (slot : Fin 9 → Fin (K+1)) :=
  branch (residualProgram (gateSlots slot))
    (fun _ => branch (WordTest.program (slot 0)) (fun _ => WordTest.program (slot 1)))

theorem eval_gate (slot : Fin 9 → Fin (K+1)) (hi : Function.Injective slot)
    (a c W : Nat) (r : RegisterFile K)
    (ha : r (slot 2)=List.replicate a true) (hc : r (slot 3)=List.replicate c true)
    (hW : r (slot 4)=List.replicate W true) :
    (gateProgram slot).eval (residualClock (gateSlots slot) a c W r+8) ⟨(gateProgram slot).start,r⟩=
      some ⟨.second (.second (.second (.second (.second (.second (UnaryCompare.result a (W+c)))))))
        (.second (wordStatus (r (slot 0))) (wordStatus (r (slot 1)))),
        residualRegisters (gateSlots slot) a c W r⟩ := by
  let out := residualRegisters (gateSlots slot) a c W r
  have he := eval_residual (gateSlots slot) (gateSlots_injective slot hi) a c W r
    (by simpa [gateSlots] using ha) (by simpa [gateSlots] using hc) (by simpa [gateSlots] using hW)
  have hx : out (slot 0)=r (slot 0) := by
    apply residualRegisters_frame
    all_goals simp [gateSlots,hi.eq_iff]
  have hy : out (slot 1)=r (slot 1) := by
    apply residualRegisters_frame
    all_goals simp [gateSlots,hi.eq_iff]
  have hX := eval_wordStatus (slot 0) out
  have hY := eval_wordStatus (slot 1) out
  have ht := branch_eval (WordTest.program (slot 0)) (fun _ => WordTest.program (slot 1))
    _ _ _ _ _ hX hY
  rw [hx,hy] at ht
  have hwhole := branch_eval (residualProgram (gateSlots slot))
    (fun _ => branch (WordTest.program (slot 0)) (fun _ => WordTest.program (slot 1)))
    _ _ _ _ _ he ht
  simpa only [gateProgram,branch,out,show (3:Nat)+3+1=7 by omega,show residualClock (gateSlots slot) a c W r+7+1=
    residualClock (gateSlots slot) a c W r+8 by omega,WordConfig.mapState] using hwhole

def residualFlag (slot : Fin 7 → Fin (K+1)) (q : Control (residualProgram slot)) : Bool :=
  match q with
  | .second (.second (.second final)) => compareTerminal (compareSlots slot) final == some .lt
  | _ => false

def gateFlag (slot : Fin 9 → Fin (K+1)) (q : Control (gateProgram slot)) : Bool :=
  match q with
  | .second edge (.second source target) =>
      residualFlag (gateSlots slot) edge && (source == .nonempty) && (target == .empty)
  | _ => false

theorem gateFlag_terminal (slot : Fin 9 → Fin (K+1)) (a c W : Nat) (px py : List Bool) :
    gateFlag slot (.second (.second (.second (.second (.second (.second (UnaryCompare.result a (W+c)))))))
      (.second (wordStatus px) (wordStatus py)))=true ↔ a<W+c ∧ px≠[] ∧ py=[] := by
  by_cases hx : px=[] <;> by_cases hy : py=[] <;>
    simp [gateFlag,residualFlag,compareTerminal_lt,wordStatus,hx,hy,and_assoc]

end QuartetApprox.MinCut.Word
