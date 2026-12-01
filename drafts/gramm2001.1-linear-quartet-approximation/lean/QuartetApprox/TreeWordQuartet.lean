module
public import QuartetApprox.TreeWordRequest
@[expose] public section
namespace QuartetApprox
set_option maxRecDepth 4000
set_option synthInstance.maxSize 10000

inductive TreeWordQuartetState where
  | query (phase : Fin 8) (answers : Fin 8 → Bool) (q : TreeWordRequest.Control)
  | restore (phase : Fin 8) (answers : Fin 8 → Bool)
  | done (tag : Fin 3)
  deriving DecidableEq
instance : Fintype TreeWordQuartetState where
  elems := ((Finset.univ : Finset (Fin 8 × (Fin 8 → Bool) × TreeWordRequest.Control)).image
    (fun p => .query p.1 p.2.1 p.2.2)) ∪
    ((Finset.univ : Finset (Fin 8 × (Fin 8 → Bool))).image (fun p => .restore p.1 p.2)) ∪
    ((Finset.univ : Finset (Fin 3)).image .done)
  complete q := by
    cases q with
    | query i ans q => exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨(i,ans,q),Finset.mem_univ _,rfl⟩))
    | restore i ans => exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨(i,ans),Finset.mem_univ _,rfl⟩))
    | done i => exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩)

namespace TreeWordQuartet
open WordProgram
open TreeWordRelabel (unary)

def labelSlots : Fin 4 → Fin 18 := ![1,2,3,17]
def queryLabels : Fin 8 → Fin 3 → Fin 4 :=
  ![![0,1,2],![0,1,3],![2,3,0],![2,3,1],![0,2,1],![0,2,3],![1,3,0],![1,3,2]]

def slots (i : Fin 8) (j : Fin 17) : Fin 18 :=
  if j=1 then labelSlots (queryLabels i 0)
  else if j=2 then labelSlots (queryLabels i 1)
  else if j=3 then labelSlots (queryLabels i 2)
  else ⟨j.val,by omega⟩

theorem slots_injective (i : Fin 8) : Function.Injective (slots i) := by fin_cases i <;> decide

theorem queryLabels_injective (i : Fin 8) : Function.Injective (queryLabels i) := by fin_cases i <;> decide

def requestProgram (i : Fin 8) := TreeWordRequest.program.mapRegisters (slots i)

def isYes : TreeWordRequest.Control → Bool
  | .second (.second .yes) => true
  | _ => false

@[simp] theorem isYes_result (k : Nat) : isYes (TreeWordRequest.resultState k)=decide (0< k) := by
  by_cases hk : k=0 <;> simp [TreeWordRequest.resultState,TreeWordPresence.resultState,isYes,hk]
  omega

def tagOfAnswers (ans : Fin 8 → Bool) : Fin 3 :=
  if (ans 0 && ans 1) || (ans 2 && ans 3) then 0
  else if (ans 4 && ans 5) || (ans 6 && ans 7) then 1 else 2

def stateAt (phase : Nat) (ans : Fin 8 → Bool) : TreeWordQuartetState :=
  if h : phase< 8 then .query ⟨phase,h⟩ ans TreeWordRequest.program.start else .done (tagOfAnswers ans)

def program : WordProgram 17 TreeWordQuartetState where
  start := stateAt 0 (fun _ => false)
  code q := match q with
    | .query i ans q => match (requestProgram i).code q with
      | .halt => .push 0 false (.restore i (Function.update ans i (isYes q)))
      | cmd => cmd.mapState (.query i ans)
    | .restore i ans => .pop 0 (stateAt (i.val+1) ans) (stateAt (i.val+1) ans) (stateAt (i.val+1) ans)
    | .done _ => .halt

/-- A finite return branch depends only on the supplied subprogram's actual
terminal control state; each return is two ordinary push/pop instructions. -/
theorem finite_call_eval {K : Nat} {Q R : Type} (P : WordProgram K Q) (D : WordProgram K R)
    (f ret exit : Q → R) (scratch : Fin (K+1))
    (hc : ∀ q,D.code (f q)=match P.code q with
      | .halt => .push scratch false (ret q)
      | instruction => instruction.mapState f)
    (hret : ∀ q,D.code (ret q)=.pop scratch (exit q) (exit q) (exit q))
    (fuel : Nat) (c final : WordConfig K Q) (he : P.eval fuel c=some final) :
    ∃ cost,cost≤ fuel+1 ∧ ∀ future,
      D.eval (cost+future) (c.mapState f)=D.eval future ⟨exit final.state,final.registers⟩ := by
  induction fuel generalizing c with
  | zero => simp only [eval,reduceCtorEq] at he
  | succ fuel ih =>
    cases hcode : P.code c.state with
    | halt =>
      simp only [eval,step,hcode,Option.some.injEq] at he
      subst final
      refine ⟨2,by omega,?_⟩
      intro future
      rw [Nat.add_comm 2 future]
      simp only [eval,step,WordConfig.mapState,hc,hcode,hret,Function.update_self,
        Bool.false_eq_true,ite_false,Function.update_idem,Function.update_eq_self]
    | push i b next =>
      simp only [eval,step,hcode] at he
      obtain ⟨cost,hcost,htrace⟩ := ih ⟨next,Function.update c.registers i (b::c.registers i)⟩ he
      refine ⟨cost+1,by omega,?_⟩
      intro future
      rw [show cost+1+future=(cost+future)+1 by omega]
      simpa only [eval,step,WordConfig.mapState,hc,hcode,WordInstruction.mapState] using htrace future
    | pop i empty zero one =>
      cases hr : c.registers i with
      | nil =>
        simp only [eval,step,hcode,hr] at he
        obtain ⟨cost,hcost,htrace⟩ := ih ⟨empty,c.registers⟩ he
        refine ⟨cost+1,by omega,?_⟩
        intro future
        rw [show cost+1+future=(cost+future)+1 by omega]
        simpa only [eval,step,WordConfig.mapState,hc,hcode,hr,WordInstruction.mapState] using htrace future
      | cons b bs =>
        simp only [eval,step,hcode,hr] at he
        obtain ⟨cost,hcost,htrace⟩ := ih ⟨if b then one else zero,Function.update c.registers i bs⟩ he
        refine ⟨cost+1,by omega,?_⟩
        intro future
        rw [show cost+1+future=(cost+future)+1 by omega]
        cases b <;> simpa only [eval,step,WordConfig.mapState,hc,hcode,hr,WordInstruction.mapState,
          Bool.false_eq_true,ite_false,ite_true] using htrace future

def actualAnswers (t : Tree Nat) (values : Fin 4 → Nat) (i : Fin 8) : Bool :=
  decide (0< TreeWordQuery.witnessCount (values (queryLabels i 0))
    (values (queryLabels i 1)) (values (queryLabels i 2)) t)

theorem eval_phase (t : Tree Nat) (unique : (labels t).Nodup) (S : Nat)
    (values : Fin 4 → Nat) (r : RegisterFile 17)
    (input : r 15=outputCode t) (size : (outputCode t).length≤ S)
    (bounds : ∀ j,values j≤ S) (saved : ∀ j,r (labelSlots j)=unary (values j))
    (clean : ∀ j : Fin 18,4≤ j.val → j.val≤ 11 → r j=[])
    (scratch : ∀ j : Fin 18,j=0 ∨ j=12 ∨ j=13 ∨ j=14 ∨ j=16 → r j=[])
    (i : Fin 8) (ans : Fin 8 → Bool) :
    ∃ cost,cost≤ TreeWordRequest.clock S+1 ∧ ∀ future,
      program.eval (cost+future) ⟨.query i ans TreeWordRequest.program.start,r⟩=
        program.eval future ⟨stateAt (i.val+1) (Function.update ans i (actualAnswers t values i)),r⟩ := by
  let k := TreeWordQuery.witnessCount (values (queryLabels i 0))
    (values (queryLabels i 1)) (values (queryLabels i 2)) t
  have hreq := TreeWordRequest.eval_request_saved (slots i) (slots_injective i) t unique S
    (values (queryLabels i 0)) (values (queryLabels i 1)) (values (queryLabels i 2)) r
    (by simpa [slots] using input) size (by
      intro j hj
      rcases hj with rfl | rfl | rfl | rfl <;>
        simp only [slots,Fin.reduceEq,ite_false] <;>
        rw [scratch _ (by simp)] <;> simp)
    (bounds _) (bounds _) (bounds _)
    (by simpa [slots] using saved (queryLabels i 0))
    (by simpa [slots] using saved (queryLabels i 1))
    (by simpa [slots] using saved (queryLabels i 2)) (by
      intro j hj4 hj11
      have hj1 : j≠1 := by intro h; subst j; simp at hj4
      have hj2 : j≠2 := by intro h; subst j; simp at hj4
      have hj3 : j≠3 := by intro h; subst j; simp at hj4
      simp only [slots,hj1,hj2,hj3,ite_false]
      exact clean ⟨j.val,by omega⟩ hj4 hj11)
    (by simpa [slots] using scratch 14 (by simp))
  have hframe : TreeWordRequest.framedResult (slots i) r=r := by
    simp only [TreeWordRequest.framedResult,slots,Fin.reduceEq,ite_false]
    funext j
    by_cases h0 : j=0
    · subst j; simp [Function.update,scratch 0 (by simp)]
    by_cases h12 : j=12
    · subst j; simp [Function.update,scratch 12 (by simp)]
    by_cases h13 : j=13
    · subst j; simp [Function.update,scratch 13 (by simp)]
    by_cases h14 : j=14
    · subst j; simp [Function.update,scratch 14 (by simp)]
    by_cases h16 : j=16
    · subst j; simp [Function.update,scratch 16 (by simp)]
    simp [Function.update,h0,h12,h13,h14,h16]
  rw [hframe] at hreq
  obtain ⟨cost,hcost,htrace⟩ := finite_call_eval (requestProgram i) program (.query i ans)
    (fun q => .restore i (Function.update ans i (isYes q)))
    (fun q => stateAt (i.val+1) (Function.update ans i (isYes q))) 0 (by
      intro q
      simp only [program]
      cases (requestProgram i).code q <;> rfl) (by intro q; rfl) _ _ _ hreq
  refine ⟨cost,hcost,?_⟩
  intro future
  simpa only [WordConfig.mapState,isYes_result,actualAnswers,k] using htrace future

def fillAnswers (phase : Nat) (ans actual : Fin 8 → Bool) (j : Fin 8) : Bool :=
  if phase≤ j.val then actual j else ans j

theorem fill_update (phase : Nat) (hp : phase< 8) (ans actual : Fin 8 → Bool) :
    fillAnswers (phase+1) (Function.update ans ⟨phase,hp⟩ (actual ⟨phase,hp⟩)) actual=
      fillAnswers phase ans actual := by
  funext j
  by_cases hj : j=⟨phase,hp⟩
  · subst j
    simp [fillAnswers]
  · have hv : j.val≠phase := fun h => hj (Fin.ext h)
    change (if phase+1≤ j.val then actual j else
      Function.update ans ⟨phase,hp⟩ (actual ⟨phase,hp⟩) j)=
      (if phase≤ j.val then actual j else ans j)
    rw [Function.update_of_ne hj]
    split_ifs <;> first | rfl | omega

theorem eval_suffix (remaining : Nat) (t : Tree Nat) (unique : (labels t).Nodup) (S : Nat)
    (values : Fin 4 → Nat) (r : RegisterFile 17)
    (input : r 15=outputCode t) (size : (outputCode t).length≤ S)
    (bounds : ∀ j,values j≤ S) (saved : ∀ j,r (labelSlots j)=unary (values j))
    (clean : ∀ j : Fin 18,4≤ j.val → j.val≤ 11 → r j=[])
    (scratch : ∀ j : Fin 18,j=0 ∨ j=12 ∨ j=13 ∨ j=14 ∨ j=16 → r j=[]) :
    ∀ phase,phase+remaining=8 → ∀ ans : Fin 8 → Bool,
      ∃ cost,cost≤ remaining*(TreeWordRequest.clock S+1)+1 ∧
        program.eval cost ⟨stateAt phase ans,r⟩=
          some ⟨.done (tagOfAnswers (fillAnswers phase ans (actualAnswers t values))),r⟩ := by
  induction remaining with
  | zero =>
    intro phase hp ans
    have hphase : phase=8 := by omega
    subst phase
    have hfill : fillAnswers 8 ans (actualAnswers t values)=ans := by
      funext j
      simp only [fillAnswers,show ¬8≤ j.val from by omega,ite_false]
    refine ⟨1,by omega,?_⟩
    simp [stateAt,hfill,eval,step,program]
  | succ remaining ih =>
    intro phase hp ans
    have hphase : phase< 8 := by omega
    obtain ⟨cost,hcost,htrace⟩ := eval_phase t unique S values r input size bounds saved clean scratch ⟨phase,hphase⟩ ans
    obtain ⟨rest,hrest,hrun⟩ := ih (phase+1) (by omega)
      (Function.update ans ⟨phase,hphase⟩ (actualAnswers t values ⟨phase,hphase⟩))
    refine ⟨cost+rest,by nlinarith,?_⟩
    simp only [stateAt,hphase,↓reduceDIte]
    rw [htrace]
    simpa only [fill_update phase hphase ans (actualAnswers t values)] using hrun

def clock (S : Nat) : Nat := 9000*(S+1)^3

/-- Eight real rooted-request calls compute the four cherry tests used by
the original quartet-tag definition. All caller registers are restored. -/
theorem eval_quartet (t : Tree Nat) (unique : (labels t).Nodup) (S : Nat)
    (values : Fin 4 → Nat) (r : RegisterFile 17)
    (input : r 15=outputCode t) (size : (outputCode t).length≤ S)
    (bounds : ∀ j,values j≤ S) (saved : ∀ j,r (labelSlots j)=unary (values j))
    (clean : ∀ j : Fin 18,4≤ j.val → j.val≤ 11 → r j=[])
    (scratch : ∀ j : Fin 18,j=0 ∨ j=12 ∨ j=13 ∨ j=14 ∨ j=16 → r j=[]) :
    program.eval (clock S) ⟨program.start,r⟩=
      some ⟨.done (tagOfAnswers (actualAnswers t values)),r⟩ := by
  obtain ⟨cost,hcost,hrun⟩ := eval_suffix 8 t unique S values r input size bounds saved clean scratch 0 rfl (fun _ => false)
  have hfill : fillAnswers 0 (fun _ => false) (actualAnswers t values)=actualAnswers t values := by
    funext j
    simp [fillAnswers]
  rw [hfill] at hrun
  have hclock : cost≤ clock S := by
    dsimp only [TreeWordRequest.clock,clock] at *
    have hpos : 0< (S+1)^3 := by positivity
    have hpow : 1≤ (S+1)^3 := by omega
    nlinarith
  have hpad := eval_add_fuel program cost (clock S-cost)
    ⟨program.start,r⟩ ⟨.done (tagOfAnswers (actualAnswers t values)),r⟩ hrun
  simpa only [show cost+(clock S-cost)=clock S by omega] using hpad

theorem actualAnswers_rootTag (t : Tree Nat) (values : Fin 4 → Nat)
    (unique : (labels t).Nodup) (injective : Function.Injective values)
    (cover : ∀ j,values j∈labels t) (i : Fin 8) :
    actualAnswers t values i=decide (rootTag t (values (queryLabels i 0))
      (values (queryLabels i 1)) (values (queryLabels i 2))=2) := by
  let a := values (queryLabels i 0)
  let b := values (queryLabels i 1)
  let c := values (queryLabels i 2)
  let q : Request Nat := ⟨a,b,c,0⟩
  have hmap := injective.comp (queryLabels_injective i)
  have hab : a≠b := hmap.ne (by decide)
  have hac : a≠c := hmap.ne (by decide)
  have hbc : b≠c := hmap.ne (by decide)
  have hproper : [q.close₁,q.close₂,q.far].Nodup := by simp [q,hab,hac,hbc]
  have hcover : ∀ x∈[q.close₁,q.close₂,q.far],x∈labels t := by
    intro x hx
    simp only [q,List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl <;> exact cover _
  have hiff := (TreeWordQuery.request_result t q unique hproper hcover).trans
    (TreeWordQuery.rootTag_result t a b c).symm
  change decide (0< TreeWordQuery.witnessCount a b c t)=decide (rootTag t a b c=2)
  exact decide_eq_decide.mpr hiff

/-- The finite eight-call truth table is exactly the source's original
quartetTag, rather than a substitute quartet objective or encoding. -/
theorem actualAnswers_tag (t : Tree Nat) (values : Fin 4 → Nat)
    (unique : (labels t).Nodup) (injective : Function.Injective values)
    (cover : ∀ j,values j∈labels t) :
    tagOfAnswers (actualAnswers t values)=quartetTag t (values 0) (values 1) (values 2) (values 3) := by
  have h0 : actualAnswers t values 0=decide (rootTag t (values 0) (values 1) (values 2)=2) :=
    actualAnswers_rootTag t values unique injective cover 0
  have h1 : actualAnswers t values 1=decide (rootTag t (values 0) (values 1) (values 3)=2) :=
    actualAnswers_rootTag t values unique injective cover 1
  have h2 : actualAnswers t values 2=decide (rootTag t (values 2) (values 3) (values 0)=2) :=
    actualAnswers_rootTag t values unique injective cover 2
  have h3 : actualAnswers t values 3=decide (rootTag t (values 2) (values 3) (values 1)=2) :=
    actualAnswers_rootTag t values unique injective cover 3
  have h4 : actualAnswers t values 4=decide (rootTag t (values 0) (values 2) (values 1)=2) :=
    actualAnswers_rootTag t values unique injective cover 4
  have h5 : actualAnswers t values 5=decide (rootTag t (values 0) (values 2) (values 3)=2) :=
    actualAnswers_rootTag t values unique injective cover 5
  have h6 : actualAnswers t values 6=decide (rootTag t (values 1) (values 3) (values 0)=2) :=
    actualAnswers_rootTag t values unique injective cover 6
  have h7 : actualAnswers t values 7=decide (rootTag t (values 1) (values 3) (values 2)=2) :=
    actualAnswers_rootTag t values unique injective cover 7
  simp only [tagOfAnswers,h0,h1,h2,h3,h4,h5,h6,h7,quartetTag,
    Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq]

theorem eval_quartet_tag (t : Tree Nat) (unique : (labels t).Nodup) (S : Nat)
    (values : Fin 4 → Nat) (injective : Function.Injective values)
    (cover : ∀ j,values j∈labels t) (r : RegisterFile 17)
    (input : r 15=outputCode t) (size : (outputCode t).length≤ S)
    (bounds : ∀ j,values j≤ S) (saved : ∀ j,r (labelSlots j)=unary (values j))
    (clean : ∀ j : Fin 18,4≤ j.val → j.val≤ 11 → r j=[])
    (scratch : ∀ j : Fin 18,j=0 ∨ j=12 ∨ j=13 ∨ j=14 ∨ j=16 → r j=[]) :
    program.eval (clock S) ⟨program.start,r⟩=
      some ⟨.done (quartetTag t (values 0) (values 1) (values 2) (values 3)),r⟩ := by
  simpa only [actualAnswers_tag t values unique injective cover] using
    eval_quartet t unique S values r input size bounds saved clean scratch

theorem eval_quartet_saved {K : Nat} (slot : Fin 18 → Fin (K+1)) (hi : Function.Injective slot)
    (t : Tree Nat) (unique : (labels t).Nodup) (S : Nat)
    (values : Fin 4 → Nat) (injective : Function.Injective values)
    (cover : ∀ j,values j∈labels t) (r : RegisterFile K)
    (input : r (slot 15)=outputCode t) (size : (outputCode t).length≤ S)
    (bounds : ∀ j,values j≤ S) (saved : ∀ j,r (slot (labelSlots j))=unary (values j))
    (clean : ∀ j : Fin 18,4≤ j.val → j.val≤ 11 → r (slot j)=[])
    (scratch : ∀ j : Fin 18,j=0 ∨ j=12 ∨ j=13 ∨ j=14 ∨ j=16 → r (slot j)=[]) :
    (program.mapRegisters slot).eval (clock S) ⟨program.start,r⟩=
      some ⟨.done (quartetTag t (values 0) (values 1) (values 2) (values 3)),r⟩ := by
  let small : RegisterFile 17 := fun i => r (slot i)
  have hembed : Function.extend slot small r=r := extend_registerFile_self slot hi r
  have he := eval_quartet_tag t unique S values injective cover small input size bounds saved clean scratch
  have hh := eval_mapRegisters program slot hi r (clock S) ⟨program.start,small⟩
  rw [he] at hh
  simpa only [WordConfig.mapRegisters,hembed,Option.map_some] using hh

end TreeWordQuartet
end QuartetApprox
