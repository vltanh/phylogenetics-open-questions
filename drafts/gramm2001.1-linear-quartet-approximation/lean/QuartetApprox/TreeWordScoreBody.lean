module
public import QuartetApprox.TreeWordQuartet
public import QuartetApprox.MachineAnchorTags
@[expose] public section
namespace QuartetApprox
set_option maxRecDepth 4000
set_option synthInstance.maxSize 10000

inductive TreeWordScoreBodyState where
  | first | second (bit : Bool) | quartet (want : Fin 3) (q : TreeWordQuartetState)
  | restore (different : Bool) | finish (different : Bool) | finishRestore | done
  deriving DecidableEq
instance : Fintype TreeWordScoreBodyState where
  elems := {.first,.second false,.second true,.restore false,.restore true,
    .finish false,.finish true,.finishRestore,.done} ∪
    ((Finset.univ : Finset (Fin 3 × TreeWordQuartetState)).image (fun p => .quartet p.1 p.2))
  complete q := by
    cases q with
    | second b => cases b <;> simp only [Finset.mem_union,Finset.mem_insert,Finset.mem_singleton,eq_self,true_or,or_true]
    | restore b => cases b <;> simp only [Finset.mem_union,Finset.mem_insert,Finset.mem_singleton,eq_self,true_or,or_true]
    | finish b => cases b <;> simp only [Finset.mem_union,Finset.mem_insert,Finset.mem_singleton,eq_self,true_or,or_true]
    | quartet i q => exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨(i,q),Finset.mem_univ _,rfl⟩)
    | _ => simp only [Finset.mem_union,Finset.mem_insert,Finset.mem_singleton,eq_self,true_or,or_true]

namespace TreeWordScoreBody
open WordProgram
open TreeWordRelabel (unary)

def slots : Fin 18 → Fin 32 := fun i => ⟨i.val,by omega⟩
theorem slots_injective : Function.Injective slots := by
  intro i j h
  have hv := congrArg (fun x : Fin 32 => x.val) h
  exact Fin.ext hv

def quartetProgram := TreeWordQuartet.program.mapRegisters slots

def getTag : TreeWordQuartetState → Fin 3
  | .done i => i
  | _ => 0

def program : WordProgram 31 TreeWordScoreBodyState where
  start := .first
  code q := match q with
    | .first => .pop 18 .done (.second false) (.second true)
    | .second b => .pop 18 .done (.quartet (decodeTagBits b false) TreeWordQuartet.program.start)
        (.quartet (decodeTagBits b true) TreeWordQuartet.program.start)
    | .quartet want q => match quartetProgram.code q with
      | .halt => .push 0 false (.restore (getTag q != want))
      | cmd => cmd.mapState (.quartet want)
    | .restore different => .pop 0 (.finish different) (.finish different) (.finish different)
    | .finish different => if different then .push 20 true .done else .push 0 false .finishRestore
    | .finishRestore => .pop 0 .done .done .done
    | .done => .halt

def resultRegisters (different : Bool) (tail : List Bool) (r : RegisterFile 31) : RegisterFile 31 :=
  let streamed := Function.update r 18 tail
  if different then Function.update streamed 20 (true::r 20) else streamed

theorem read_eval (value : Fin 3) (tail : List Bool) (r : RegisterFile 31)
    (input : r 18=tagBits value++tail) (future : Nat) :
    program.eval (future+2) ⟨.first,r⟩=
      program.eval future ⟨.quartet value TreeWordQuartet.program.start,Function.update r 18 tail⟩ := by
  fin_cases value <;> simp [eval,step,program,input,tagBits,decodeTagBits,Function.update_idem]

theorem finish_eval (different : Bool) (r : RegisterFile 31) :
    program.eval 3 ⟨.finish different,r⟩=
      some ⟨.done,if different then Function.update r 20 (true::r 20) else r⟩ := by
  cases different <;> simp [eval,step,program,Function.update_idem,Function.update_eq_self]

def clock (S : Nat) : Nat := 10000*(S+1)^3

/-- One genuine scoring step reads the source's literal two-bit profile tag,
+computes the original quartetTag by eight actual request calls, and adds
+exactly its disagreement bit to the unary objective accumulator. -/
theorem eval_score (t : Tree Nat) (unique : (labels t).Nodup) (S : Nat)
    (values : Fin 4 → Nat) (injective : Function.Injective values)
    (cover : ∀ j,values j∈labels t) (value : Fin 3) (tail : List Bool) (r : RegisterFile 31)
    (input : r 15=outputCode t) (size : (outputCode t).length≤ S)
    (bounds : ∀ j,values j≤ S) (saved : ∀ j,r (slots (TreeWordQuartet.labelSlots j))=unary (values j))
    (clean : ∀ j : Fin 18,4≤ j.val → j.val≤ 11 → r (slots j)=[])
    (scratch : ∀ j : Fin 18,j=0 ∨ j=12 ∨ j=13 ∨ j=14 ∨ j=16 → r (slots j)=[])
    (source : r 18=tagBits value++tail) :
    program.eval (clock S) ⟨.first,r⟩=
      some ⟨.done,resultRegisters
        (quartetTag t (values 0) (values 1) (values 2) (values 3) != value) tail r⟩ := by
  let r' := Function.update r (18 : Fin 32) tail
  have outside (j : Fin 18) : slots j≠18 := by
    intro h
    have hv := congrArg (fun x : Fin 32 => x.val) h
    dsimp [slots] at hv
    omega
  have hquartet := TreeWordQuartet.eval_quartet_saved slots slots_injective t unique S values injective cover r'
    (by simpa [r',slots,Function.update] using input) size bounds (by
      intro j
      simpa only [r',Function.update_of_ne (outside _)] using saved j) (by
      intro j hj4 hj11
      simpa only [r',Function.update_of_ne (outside _)] using clean j hj4 hj11) (by
      intro j hj
      simpa only [r',Function.update_of_ne (outside _)] using scratch j hj)
  let actual := quartetTag t (values 0) (values 1) (values 2) (values 3)
  obtain ⟨cost,hcost,htrace⟩ := TreeWordQuartet.finite_call_eval quartetProgram program
    (.quartet value) (fun q => .restore (getTag q != value)) (fun q => .finish (getTag q != value)) 0
    (by intro q; simp only [program]; cases quartetProgram.code q <;> rfl)
    (by intro q; rfl) _ _ _ hquartet
  have hrun : program.eval (cost+5) ⟨.first,r⟩=
      some ⟨.done,resultRegisters (actual != value) tail r⟩ := by
    rw [show cost+5=(cost+3)+2 by omega,read_eval value tail r source]
    have hphase : program.eval (cost+3) ⟨.quartet value TreeWordQuartet.program.start,r'⟩=
        program.eval 3 ⟨.finish (actual != value),r'⟩ := by
      simpa only [WordConfig.mapState,getTag,actual] using htrace 3
    rw [hphase,finish_eval]
    simp [r',resultRegisters]
  have hbudget : cost+5≤ clock S := by
    dsimp only [clock,TreeWordQuartet.clock] at *
    have hpos : 0< (S+1)^3 := by positivity
    nlinarith
  have hpad := eval_add_fuel program (cost+5) (clock S-(cost+5))
    ⟨.first,r⟩ ⟨.done,resultRegisters (actual != value) tail r⟩ hrun
  simpa only [show cost+5+(clock S-(cost+5))=clock S by omega] using hpad

end TreeWordScoreBody
end QuartetApprox
