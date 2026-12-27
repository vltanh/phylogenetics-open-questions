module
public import QuartetApprox.TreeWordTripleData
@[expose] public section
namespace QuartetApprox
set_option maxRecDepth 4000
set_option synthInstance.maxSize 10000

inductive TreeWordTripleBodyState where
  | first | second (bit : Bool) | request (want : Fin 3) (q : TreeWordRequest.Control)
  | restore (different : Bool) | finish (different : Bool) | finishRestore | done
  deriving DecidableEq
instance : Fintype TreeWordTripleBodyState where
  elems := {.first,.second false,.second true,.restore false,.restore true,
    .finish false,.finish true,.finishRestore,.done} ∪
    ((Finset.univ : Finset (Fin 3 × TreeWordRequest.Control)).image (fun p => .request p.1 p.2))
  complete q := by
    cases q with
    | second b => cases b <;> simp only [Finset.mem_union,Finset.mem_insert,Finset.mem_singleton,eq_self,true_or,or_true]
    | restore b => cases b <;> simp only [Finset.mem_union,Finset.mem_insert,Finset.mem_singleton,eq_self,true_or,or_true]
    | finish b => cases b <;> simp only [Finset.mem_union,Finset.mem_insert,Finset.mem_singleton,eq_self,true_or,or_true]
    | request i q => exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨(i,q),Finset.mem_univ _,rfl⟩)
    | _ => simp only [Finset.mem_union,Finset.mem_insert,Finset.mem_singleton,eq_self,true_or,or_true]

namespace TreeWordTripleBody
open WordProgram
open TreeWordRelabel (unary)
open TreeWordTripleData (StrictTriple requestLabels wantedRequest)

def coordinateSlots : Fin 3 → Fin 32 := ![1,2,3]
def slots (value : Fin 3) (j : Fin 17) : Fin 32 :=
  if j=1 then coordinateSlots (requestLabels value 0)
  else if j=2 then coordinateSlots (requestLabels value 1)
  else if j=3 then coordinateSlots (requestLabels value 2)
  else ⟨j.val,by omega⟩
theorem slots_injective (value : Fin 3) : Function.Injective (slots value) := by fin_cases value <;> decide

def requestProgram (value : Fin 3) := TreeWordRequest.program.mapRegisters (slots value)

def program : WordProgram 31 TreeWordTripleBodyState where
  start := .first
  code q := match q with
    | .first => .pop 18 .done (.second false) (.second true)
    | .second b => .pop 18 .done (.request (decodeTagBits b false) TreeWordRequest.program.start)
        (.request (decodeTagBits b true) TreeWordRequest.program.start)
    | .request want q => match (requestProgram want).code q with
      | .halt => .push 0 false (.restore (!TreeWordQuartet.isYes q))
      | cmd => cmd.mapState (.request want)
    | .restore different => .pop 0 (.finish different) (.finish different) (.finish different)
    | .finish different => if different then .push 20 true .done else .push 0 false .finishRestore
    | .finishRestore => .pop 0 .done .done .done
    | .done => .halt

theorem read_eval (value : Fin 3) (tail : List Bool) (r : RegisterFile 31)
    (input : r 18=tagBits value++tail) (future : Nat) :
    program.eval (future+2) ⟨.first,r⟩=
      program.eval future ⟨.request value TreeWordRequest.program.start,Function.update r 18 tail⟩ := by
  fin_cases value <;> simp [eval,step,program,input,tagBits,decodeTagBits,Function.update_idem]

theorem finish_eval (different : Bool) (r : RegisterFile 31) :
    program.eval 3 ⟨.finish different,r⟩=
      some ⟨.done,if different then Function.update r 20 (true::r 20) else r⟩ := by
  cases different <;> simp [eval,step,program,Function.update_idem,Function.update_eq_self]

def clock (S : Nat) : Nat := 2000*(S+1)^3

/-- Exact rooted-profile disagreement evaluation: the source tag selects
the original wanted triplet, and a genuine request execution supplies its
satisfaction bit. The original tree code and caller registers survive. -/
theorem eval_score (n S x y z : Nat) (t : Tree Nat) (valid : onLabels n t)
    (hx : x< n) (hy : y< n) (hz : z< n) (strict : StrictTriple x y z)
    (value : Fin 3) (tail : List Bool) (r : RegisterFile 31)
    (input : r 15=outputCode t) (size : (outputCode t).length≤ S) (nS : n≤ S)
    (h1 : r 1=unary x) (h2 : r 2=unary y) (h3 : r 3=unary z)
    (clean : ∀ j : Fin 32,4≤ j.val → j.val≤ 11 → r j=[])
    (scratch : ∀ j : Fin 32,j=0 ∨ j=12 ∨ j=13 ∨ j=14 ∨ j=16 → r j=[])
    (source : r 18=tagBits value++tail) :
    program.eval (clock S) ⟨.first,r⟩=
      some ⟨.done,TreeWordScoreBody.resultRegisters (tag t [x,y,z] != value) tail r⟩ := by
  let r' := Function.update r (18 : Fin 32) tail
  let values : Fin 3 → Nat := ![x,y,z]
  let q := wantedRequest values value
  let k := TreeWordQuery.witnessCount q.close₁ q.close₂ q.far t
  have scratch' (j : Fin 32) (hj : j=0 ∨ j=12 ∨ j=13 ∨ j=14 ∨ j=16) : r' j=[] := by
    have hj18 : j≠18 := by
      rcases hj with rfl | rfl | rfl | rfl | rfl <;> decide
    simpa only [r',Function.update_of_ne hj18] using scratch j hj
  have outside (j : Fin 17) : slots value j≠18 := by
    fin_cases value <;> fin_cases j <;> decide
  have hsaved (j : Fin 3) : r' (coordinateSlots j)=unary (values j) := by
    fin_cases j
    · simpa [r',coordinateSlots,values,Function.update] using h1
    · simpa [r',coordinateSlots,values,Function.update] using h2
    · simpa [r',coordinateSlots,values,Function.update] using h3
  have hbounds (j : Fin 3) : values j≤ S := by fin_cases j <;> simp [values] <;> omega
  have hreq := TreeWordRequest.eval_request_saved (slots value) (slots_injective value) t (nodup_onLabels n t valid)
    S q.close₁ q.close₂ q.far r' (by simpa [slots,r',Function.update] using input) size (by
      intro i hi
      rcases hi with rfl | rfl | rfl | rfl <;>
        simp only [slots,Fin.reduceEq,ite_false] <;>
        rw [scratch' _ (by simp)] <;> simp)
    (hbounds _) (hbounds _) (hbounds _)
    (by simpa [slots,q,wantedRequest] using hsaved (requestLabels value 0))
    (by simpa [slots,q,wantedRequest] using hsaved (requestLabels value 1))
    (by simpa [slots,q,wantedRequest] using hsaved (requestLabels value 2)) (by
      intro j hj4 hj11
      have hj1 : j≠1 := by intro he; subst j; simp at hj4
      have hj2 : j≠2 := by intro he; subst j; simp at hj4
      have hj3 : j≠3 := by intro he; subst j; simp at hj4
      simp only [slots,hj1,hj2,hj3,ite_false]
      have hclean := clean ⟨j.val,by omega⟩ hj4 hj11
      have hj18 : (⟨j.val,by omega⟩ : Fin 32)≠18 := by
        intro he
        have hv := congrArg (fun i : Fin 32 => i.val) he
        dsimp at hv
        omega
      simpa only [r',Function.update_of_ne hj18] using hclean)
    (by simpa [slots] using scratch' 14 (by simp))
  have hframe : TreeWordRequest.framedResult (slots value) r'=r' := by
    funext j
    by_cases hj0 : j=0
    · subst j; simp [TreeWordRequest.framedResult,slots,Function.update,scratch' 0 (by simp)]
    by_cases hj12 : j=12
    · subst j; simp [TreeWordRequest.framedResult,slots,Function.update,scratch' 12 (by simp)]
    by_cases hj13 : j=13
    · subst j; simp [TreeWordRequest.framedResult,slots,Function.update,scratch' 13 (by simp)]
    by_cases hj14 : j=14
    · subst j; simp [TreeWordRequest.framedResult,slots,Function.update,scratch' 14 (by simp)]
    by_cases hj16 : j=16
    · subst j; simp [TreeWordRequest.framedResult,slots,Function.update,scratch' 16 (by simp)]
    simp [TreeWordRequest.framedResult,slots,Function.update,hj0,hj12,hj13,hj14,hj16]
  rw [hframe] at hreq
  obtain ⟨cost,hcost,htrace⟩ := TreeWordQuartet.finite_call_eval (requestProgram value) program
    (.request value) (fun q => .restore (!TreeWordQuartet.isYes q)) (fun q => .finish (!TreeWordQuartet.isYes q)) 0
    (by intro q; simp only [program]; cases (requestProgram value).code q <;> rfl)
    (by intro q; rfl) _ _ _ hreq
  have hiff : 0< k ↔ tag t [x,y,z]=value :=
    TreeWordTripleData.wanted_witness_iff n x y z t valid hx hy hz strict value
  have hbad : (!TreeWordQuartet.isYes (TreeWordRequest.resultState k))=(tag t [x,y,z] != value) := by
    rw [TreeWordQuartet.isYes_result]
    by_cases he : tag t [x,y,z]=value
    · have hk := hiff.mpr he
      simp [he,hk]
    · have hk : ¬0< k := fun hh => he (hiff.mp hh)
      simp [he,hk]
  have hrun : program.eval (cost+5) ⟨.first,r⟩=
      some ⟨.done,TreeWordScoreBody.resultRegisters (tag t [x,y,z] != value) tail r⟩ := by
    rw [show cost+5=(cost+3)+2 by omega,read_eval value tail r source]
    have hphase : program.eval (cost+3) ⟨.request value TreeWordRequest.program.start,r'⟩=
        program.eval 3 ⟨.finish (tag t [x,y,z] != value),r'⟩ := by
      simpa only [WordConfig.mapState,hbad,k] using htrace 3
    rw [hphase,finish_eval]
    simp [r',TreeWordScoreBody.resultRegisters]
  have hbudget : cost+5≤ clock S := by
    dsimp only [clock,TreeWordRequest.clock] at hcost ⊢
    have hp : 0< (S+1)^3 := by positivity
    nlinarith only [hcost,hp]
  have hpad := eval_add_fuel program (cost+5) (clock S-(cost+5))
    ⟨.first,r⟩ ⟨.done,TreeWordScoreBody.resultRegisters (tag t [x,y,z] != value) tail r⟩ hrun
  simpa only [show cost+5+(clock S-(cost+5))=clock S by omega] using hpad

end TreeWordTripleBody
end QuartetApprox
