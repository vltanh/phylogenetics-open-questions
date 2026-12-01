module
public import QuartetApprox.TreeWordInspect
public import QuartetApprox.TreeQueries
@[expose] public section
namespace QuartetApprox
set_option maxRecDepth 4000
set_option synthInstance.maxSize 10000

abbrev TreeWordInspectControl := WordProgram.SequenceState
  (WordProgram.SequenceState Bool (WordProgram.SequenceState Bool WordCopyState))
  (WordProgram.SequenceState TreeWordMaskState TreeWordMaskTestState)

inductive TreeWordQueryState where
  | node | restore (bit : Bool) | advance | label | inspectReturn | halt
  | inspect (q : TreeWordInspectControl)
  deriving DecidableEq
instance : Fintype TreeWordQueryState where
  elems := {.node,.restore false,.restore true,.advance,.label,.inspectReturn,.halt} ∪ Finset.univ.image .inspect
  complete q := by
    cases q with
    | restore b => cases b <;> simp only [Finset.mem_union,Finset.mem_insert,Finset.mem_singleton,
        Finset.mem_image,Finset.mem_univ,true_and,or_true,true_or,eq_self]
    | _ => simp only [Finset.mem_union,Finset.mem_insert,Finset.mem_singleton,
        Finset.mem_image,Finset.mem_univ,true_and,TreeWordQueryState.inspect.injEq,exists_eq,or_true,true_or,eq_self]

namespace TreeWordQuery
open WordProgram
open TreeWordRelabel (unary unary_zero unary_succ)

def program : WordProgram 14 TreeWordQueryState where
  start := .node
  code q := match q with
    | .node => .pop 0 .halt (.restore false) (.restore true)
    | .restore b => .push 0 b (.inspect TreeWordInspect.program.start)
    | .advance => .pop 0 .halt .node .label
    | .label => .pop 0 .halt .node .label
    | .inspectReturn => .pop 0 .advance .advance .advance
    | .halt => .halt
    | .inspect q => match TreeWordInspect.program.code q with
      | .halt => .push 0 false .inspectReturn
      | cmd => cmd.mapState .inspect

def nodeHit (a b c : Nat) (t : Tree Nat) : Nat :=
  if a∈labels t ∧ b∈labels t ∧ c∉labels t then 1 else 0

def witnessCount (a b c : Nat) : Tree Nat → Nat
  | .tip x => nodeHit a b c (.tip x)
  | .fork l r => nodeHit a b c (.fork l r)+witnessCount a b c l+witnessCount a b c r

def nodeCount : Tree Nat → Nat
  | .tip _ => 1
  | .fork l r => 1+nodeCount l+nodeCount r

def stepBudget (S a b c : Nat) : Nat := (203*(a+b+c+1)+12)*(S+1)+50

def resultRegisters (k : Nat) (tail : List Bool) (r : RegisterFile 14) : RegisterFile 14 :=
  Function.update (Function.update (Function.update (Function.update r 0 tail) 12 tail) 13 [])
    14 (unary k++r 14)

@[simp] theorem result_frame (k : Nat) (tail : List Bool) (r : RegisterFile 14)
    (j : Fin 15) (h0 : j≠0) (h12 : j≠12) (h13 : j≠13) (h14 : j≠14) :
    resultRegisters k tail r j=r j := by
  simp [resultRegisters,Function.update_of_ne h0,Function.update_of_ne h12,
    Function.update_of_ne h13,Function.update_of_ne h14]

theorem inspect_frame (a b c : Nat) (t : Tree Nat) (tail : List Bool) (r : RegisterFile 14)
    (j : Fin 15) (h12 : j≠12) (h13 : j≠13) (h14 : j≠14) :
    TreeWordInspect.resultRegisters a b c t tail r j=r j := by
  by_cases h : a∈labels t ∧ b∈labels t ∧ c∉labels t <;>
    simp [TreeWordInspect.resultRegisters,h,Function.update,h12,h13,h14]

theorem inspect_counter (a b c : Nat) (t : Tree Nat) (tail : List Bool) (r : RegisterFile 14) :
    TreeWordInspect.resultRegisters a b c t tail r 14=unary (nodeHit a b c t)++r 14 := by
  by_cases h : a∈labels t ∧ b∈labels t ∧ c∉labels t <;>
    simp [TreeWordInspect.resultRegisters,nodeHit,h,unary,Function.update]

@[simp] theorem inspect_cache (a b c : Nat) (t : Tree Nat) (tail : List Bool) (r : RegisterFile 14) :
    TreeWordInspect.resultRegisters a b c t tail r 12=tail := by
  by_cases h : a∈labels t ∧ b∈labels t ∧ c∉labels t <;>
    simp [TreeWordInspect.resultRegisters,h,Function.update]

@[simp] theorem inspect_work (a b c : Nat) (t : Tree Nat) (tail : List Bool) (r : RegisterFile 14) :
    TreeWordInspect.resultRegisters a b c t tail r 13=[] := by
  by_cases h : a∈labels t ∧ b∈labels t ∧ c∉labels t <;>
    simp [TreeWordInspect.resultRegisters,h,Function.update]

theorem result_after_inspect (a b c : Nat) (t : Tree Nat) (tail input : List Bool)
    (r : RegisterFile 14) (k : Nat) (rest : List Bool) :
    resultRegisters k rest (Function.update (TreeWordInspect.resultRegisters a b c t tail r) 0 input)=
      resultRegisters (nodeHit a b c t+k) rest r := by
  funext j
  by_cases h14 : j=14
  · subst j
    simp only [resultRegisters,Function.update_self,Function.update_of_ne (show (14 : Fin 15)≠0 by decide),inspect_counter]
    rw [Nat.add_comm (nodeHit a b c t) k,TreeWordMask.unary_add,List.append_assoc]
  · by_cases h13 : j=13
    · subst j; simp [resultRegisters,Function.update]
    · by_cases h12 : j=12
      · subst j; simp [resultRegisters,Function.update]
      · by_cases h0 : j=0
        · subst j; simp [resultRegisters,Function.update]
        · simp only [resultRegisters,Function.update_of_ne h0,Function.update_of_ne h12,
            Function.update_of_ne h13,Function.update_of_ne h14,inspect_frame a b c t tail r j h12 h13 h14]

theorem result_compose (k l : Nat) (tail middle : List Bool) (r : RegisterFile 14) :
    resultRegisters l tail (resultRegisters k middle r)=resultRegisters (k+l) tail r := by
  funext j
  by_cases h14 : j=14
  · subst j
    simp only [resultRegisters,Function.update_self]
    rw [Nat.add_comm k l,TreeWordMask.unary_add,List.append_assoc]
  · by_cases h13 : j=13
    · subst j; simp [resultRegisters,Function.update]
    · by_cases h12 : j=12
      · subst j; simp [resultRegisters,Function.update]
      · by_cases h0 : j=0
        · subst j; simp [resultRegisters,Function.update]
        · simp [resultRegisters,Function.update,h0,h12,h13,h14]

theorem inspect_eval (t : Tree Nat) (unique : (labels t).Nodup) (a b c : Nat)
    (tail : List Bool) (r : RegisterFile 14)
    (input : r 0=outputCode t++tail) (ha : r 1=unary a) (hb : r 2=unary b) (hc : r 3=unary c)
    (h4 : r 4=[]) (h5 : r 5=[]) (h6 : r 6=[]) (h7 : r 7=[])
    (h8 : r 8=[]) (h9 : r 9=[]) (h10 : r 10=[]) (h11 : r 11=[]) :
    ∃ cost,cost≤ TreeWordInspect.clock a b c t r+1 ∧ ∀ future,
      program.eval (cost+future) ⟨.inspect TreeWordInspect.program.start,r⟩=
        program.eval future ⟨.advance,TreeWordInspect.resultRegisters a b c t tail r⟩ := by
  obtain ⟨final,he,hr⟩ := TreeWordInspect.eval_inspect t unique a b c tail r input ha hb hc h4 h5 h6 h7 h8 h9 h10 h11
  obtain ⟨cost,hcost,hh⟩ := subroutine_eval TreeWordInspect.program program TreeWordQueryState.inspect
    .inspectReturn .advance 0 (by
      intro q
      simp only [program]
      cases TreeWordInspect.program.code q <;> rfl) rfl _ _ _ he
  refine ⟨cost,hcost,?_⟩
  intro future
  simpa only [WordConfig.mapState,hr] using hh future

theorem enter_inspect (b : Bool) (tail : List Bool) (r : RegisterFile 14)
    (input : r 0=b::tail) (future : Nat) :
    program.eval (future+2) ⟨.node,r⟩=
      program.eval future ⟨.inspect TreeWordInspect.program.start,r⟩ := by
  have hrestore : Function.update (Function.update r (0 : Fin 15) tail) 0 (b::tail)=r := by
    rw [Function.update_idem,← input,Function.update_eq_self]
  cases b <;> simp only [eval,step,program,input,Bool.false_eq_true,ite_false,ite_true,
    Function.update_self,hrestore]

theorem label_eval (x : Nat) (tail : List Bool) (r : RegisterFile 14)
    (input : r 0=unary x++false::tail) (future : Nat) :
    program.eval (x+1+future) ⟨.label,r⟩=
      program.eval future ⟨.node,Function.update r 0 tail⟩ := by
  induction x generalizing r with
  | zero =>
    rw [show 0+1+future=future+1 by omega]
    simp [eval,step,program,input,unary_zero]
  | succ x ih =>
    rw [show (x+1)+1+future=(x+1+future)+1 by omega]
    have hstep : program.eval ((x+1+future)+1) ⟨.label,r⟩=
        program.eval (x+1+future) ⟨.label,Function.update r 0 (unary x++false::tail)⟩ := by
      simp [eval,step,program,input,unary_succ]
    rw [hstep,ih _ (by simp),Function.update_idem]

theorem inspect_leaf_result (a b c x : Nat) (tail : List Bool) (r : RegisterFile 14) :
    Function.update (TreeWordInspect.resultRegisters a b c (.tip x) tail r) 0 tail=
      resultRegisters (nodeHit a b c (.tip x)) tail r := by
  by_cases h : a∈labels (.tip x) ∧ b∈labels (.tip x) ∧ c∉labels (.tip x) <;>
    funext j <;> fin_cases j <;>
    simp [TreeWordInspect.resultRegisters,resultRegisters,nodeHit,h,Function.update,unary]

theorem inspect_budget (S a b c : Nat) (t : Tree Nat) (r : RegisterFile 14)
    (h0 : (r 0).length≤ S) (h12 : (r 12).length≤ S) (h13 : (r 13).length≤ S)
    (ht : (outputCode t).length≤ S) :
    TreeWordInspect.clock a b c t r+S+6≤ stepBudget S a b c := by
  have hmask := (TreeWordMask.clock_bound a b c t).trans (Nat.mul_le_mul_left (203*(a+b+c+1)) ht)
  dsimp only [TreeWordInspect.clock,stepBudget]
  nlinarith

/-- The actual outer loop visits every original preorder node. It records
exactly the number of real clades containing the close pair and excluding
the far label, with an explicit polynomial bound on its word instructions. -/
theorem tree_eval (t : Tree Nat) (unique : (labels t).Nodup) (S a b c : Nat)
    (tail : List Bool) (r : RegisterFile 14)
    (input : r 0=outputCode t++tail) (size : (outputCode t++tail).length≤ S)
    (cache : (r 12).length≤ S) (work : (r 13).length≤ S)
    (ha : r 1=unary a) (hb : r 2=unary b) (hc : r 3=unary c)
    (h4 : r 4=[]) (h5 : r 5=[]) (h6 : r 6=[]) (h7 : r 7=[])
    (h8 : r 8=[]) (h9 : r 9=[]) (h10 : r 10=[]) (h11 : r 11=[]) :
    ∃ cost,cost≤ nodeCount t*stepBudget S a b c ∧ ∀ future,
      program.eval (cost+future) ⟨.node,r⟩=
        program.eval future ⟨.node,resultRegisters (witnessCount a b c t) tail r⟩ := by
  induction t generalizing tail r with
  | tip x =>
    obtain ⟨cost,hcost,htrace⟩ := inspect_eval (.tip x) unique a b c tail r
      input ha hb hc h4 h5 h6 h7 h8 h9 h10 h11
    let s := TreeWordInspect.resultRegisters a b c (.tip x) tail r
    have hs0 : s 0=outputCode (.tip x)++tail := by simpa [s,inspect_frame] using input
    have hx : x≤ S := by
      simp only [outputCode,List.length_cons,List.length_append,List.length_replicate,List.length_nil] at size
      omega
    have hbudget := inspect_budget S a b c (.tip x) r (by simpa [input] using size) cache work
      (by simp only [List.length_append] at size ⊢; omega)
    refine ⟨cost+x+4,by simp only [nodeCount]; omega,?_⟩
    intro future
    rw [show cost+x+4+future=(cost+((x+1+future)+1))+2 by omega,
      enter_inspect true (unary x++false::tail) r (by simpa [outputCode,TreeWordRelabel.unary,List.append_assoc] using input),htrace]
    have hstep : program.eval ((x+1+future)+1) ⟨.advance,s⟩=
        program.eval (x+1+future) ⟨.label,Function.update s 0 (unary x++false::tail)⟩ := by
      simp [eval,step,program,hs0,outputCode,TreeWordRelabel.unary,List.append_assoc]
    rw [hstep,label_eval x tail _ (by simp),Function.update_idem]
    simp only [s,inspect_leaf_result,witnessCount]
  | fork l t hl ht =>
    obtain ⟨cost,hcost,htrace⟩ := inspect_eval (.fork l t) unique a b c tail r
      input ha hb hc h4 h5 h6 h7 h8 h9 h10 h11
    let seen := TreeWordInspect.resultRegisters a b c (.fork l t) tail r
    let s := Function.update seen (0 : Fin 15) (outputCode l++(outputCode t++tail))
    have hseen0 : seen 0=outputCode (.fork l t)++tail := by simpa [seen,inspect_frame] using input
    have hchildSize : (outputCode l++(outputCode t++tail)).length≤ S := by
      simpa [outputCode,List.length_append] using (show (outputCode l).length+((outputCode t).length+tail.length)≤ S by
        simp only [outputCode,List.length_cons,List.length_append] at size
        omega)
    have htail : tail.length≤ S := by simp only [List.length_append] at size; omega
    obtain ⟨costL,hcostL,hleft⟩ := hl unique.of_append_left (outputCode t++tail) s (by simp [s]) hchildSize
      (by simpa only [s,Function.update_of_ne (show (12 : Fin 15)≠0 by decide),seen,inspect_cache] using htail)
      (by simp only [s,Function.update_of_ne (show (13 : Fin 15)≠0 by decide),seen,inspect_work,List.length_nil]; omega)
      (by simpa [s,seen,Function.update,inspect_frame] using ha)
      (by simpa [s,seen,Function.update,inspect_frame] using hb)
      (by simpa [s,seen,Function.update,inspect_frame] using hc)
      (by simpa [s,seen,Function.update,inspect_frame] using h4)
      (by simpa [s,seen,Function.update,inspect_frame] using h5)
      (by simpa [s,seen,Function.update,inspect_frame] using h6)
      (by simpa [s,seen,Function.update,inspect_frame] using h7)
      (by simpa [s,seen,Function.update,inspect_frame] using h8)
      (by simpa [s,seen,Function.update,inspect_frame] using h9)
      (by simpa [s,seen,Function.update,inspect_frame] using h10)
      (by simpa [s,seen,Function.update,inspect_frame] using h11)
    let left := resultRegisters (witnessCount a b c l) (outputCode t++tail) s
    have hrightSize : (outputCode t++tail).length≤ S := by
      simp only [List.length_append] at hchildSize ⊢
      omega
    obtain ⟨costR,hcostR,hright⟩ := ht unique.of_append_right tail left (by simp [left,resultRegisters,Function.update]) hrightSize
      (by simpa [left,resultRegisters,Function.update] using hrightSize)
      (by simp [left,resultRegisters,Function.update])
      (by simpa [left,s,seen,Function.update,inspect_frame] using ha)
      (by simpa [left,s,seen,Function.update,inspect_frame] using hb)
      (by simpa [left,s,seen,Function.update,inspect_frame] using hc)
      (by simpa [left,s,seen,Function.update,inspect_frame] using h4)
      (by simpa [left,s,seen,Function.update,inspect_frame] using h5)
      (by simpa [left,s,seen,Function.update,inspect_frame] using h6)
      (by simpa [left,s,seen,Function.update,inspect_frame] using h7)
      (by simpa [left,s,seen,Function.update,inspect_frame] using h8)
      (by simpa [left,s,seen,Function.update,inspect_frame] using h9)
      (by simpa [left,s,seen,Function.update,inspect_frame] using h10)
      (by simpa [left,s,seen,Function.update,inspect_frame] using h11)
    have hbudget := inspect_budget S a b c (.fork l t) r (by simpa [input] using size) cache work
      (by simp only [List.length_append] at size ⊢; omega)
    have hfinal : resultRegisters (witnessCount a b c t) tail left=
        resultRegisters (witnessCount a b c (.fork l t)) tail r := by
      rw [show left=resultRegisters (witnessCount a b c l) (outputCode t++tail) s from rfl,result_compose]
      simpa only [s,seen,witnessCount,Nat.add_assoc] using result_after_inspect a b c (.fork l t) tail
        (outputCode l++(outputCode t++tail)) r (witnessCount a b c l+witnessCount a b c t) tail
    refine ⟨cost+3+costL+costR,by simp only [nodeCount]; nlinarith,?_⟩
    intro future
    rw [show cost+3+costL+costR+future=(cost+((costL+(costR+future))+1))+2 by omega,
      enter_inspect false (outputCode l++(outputCode t++tail)) r
        (by simpa [outputCode,List.append_assoc] using input),htrace]
    have hstep : program.eval ((costL+(costR+future))+1) ⟨.advance,seen⟩=
        program.eval (costL+(costR+future)) ⟨.node,s⟩ := by
      simp [eval,step,program,hseen0,outputCode,List.append_assoc,s]
    rw [hstep,hleft,hright,hfinal]

theorem nodeCount_le_code (t : Tree Nat) : nodeCount t≤ (outputCode t).length := by
  induction t with
  | tip x => simp [nodeCount,outputCode]
  | fork l t hl ht => simp only [nodeCount,outputCode,List.length_cons,List.length_append]; omega

theorem witnessCount_positive (t : Tree Nat) (q : Request Nat) :
    0< witnessCount q.close₁ q.close₂ q.far t ↔ pairClade t q := by
  have hhit (u : Tree Nat) : 0< nodeHit q.close₁ q.close₂ q.far u ↔
      q.close₁∈clade u ∧ q.close₂∈clade u ∧ q.far∉clade u := by
    simp only [mem_clade]
    by_cases h : q.close₁∈labels u ∧ q.close₂∈labels u ∧ q.far∉labels u <;> simp [nodeHit,h]
  induction t with
  | tip x => simpa [witnessCount,pairClade,edgeNames] using hhit (.tip x)
  | fork l t hl ht =>
    simp only [witnessCount,Nat.add_pos_iff_pos_or_pos,hhit,hl,ht]
    simp only [pairClade,edgeNames,List.mem_cons,List.mem_append,or_and_right,exists_or,exists_eq_left]
    exact or_assoc

/-- The numerical witness produced by the actual word program evaluates the
original rooted request, on its original distinctly labeled tree model. -/
theorem request_result (t : Tree Nat) (q : Request Nat)
    (unique : (labels t).Nodup) (proper : [q.close₁,q.close₂,q.far].Nodup)
    (cover : ∀ x∈[q.close₁,q.close₂,q.far],x∈labels t) :
    0< witnessCount q.close₁ q.close₂ q.far t ↔ summarize (queryColor q) t=.resolved 2 :=
  (witnessCount_positive t q).trans (request_clade_iff t q unique proper cover).symm

theorem rootTag_result (t : Tree Nat) (a b c : Nat) :
    rootTag t a b c=2 ↔ summarize (queryColor (Request.mk a b c 0)) t=.resolved 2 := by
  change (match summarize (queryColor (Request.mk a b c 0)) t with
    | .resolved i => i | _ => 0)=2 ↔ _
  cases h : summarize (queryColor (Request.mk a b c 0)) t <;> simp

theorem query_budget (S a b c : Nat) (t : Tree Nat)
    (hS : (outputCode t).length≤ S) (ha : a≤ S) (hb : b≤ S) (hc : c≤ S) :
    nodeCount t*stepBudget S a b c+2≤ 1002*(S+1)^3 := by
  have hnodes := (nodeCount_le_code t).trans hS
  have hstep : stepBudget S a b c≤1000*(S+1)^2 := by
    dsimp only [stepBudget]
    have hfactor : 203*(a+b+c+1)+12≤609*S+215 := by omega
    have hm := Nat.mul_le_mul_right (S+1) hfactor
    nlinarith
  have hm := Nat.mul_le_mul hnodes hstep
  nlinarith [show (S+1)^3=(S+1)*(S+1)^2 by ring]

/-- A complete uniform query evaluator, with a cubic word-instruction clock
in the serialized input bound. The exact witness count is returned in
register14; the query labels and all saved caller registers remain intact. -/
theorem eval_query (t : Tree Nat) (unique : (labels t).Nodup) (S a b c : Nat)
    (r : RegisterFile 14) (input : r 0=outputCode t) (size : (outputCode t).length≤ S)
    (cache : (r 12).length≤ S) (work : (r 13).length≤ S)
    (haS : a≤ S) (hbS : b≤ S) (hcS : c≤ S)
    (ha : r 1=unary a) (hb : r 2=unary b) (hc : r 3=unary c)
    (h4 : r 4=[]) (h5 : r 5=[]) (h6 : r 6=[]) (h7 : r 7=[])
    (h8 : r 8=[]) (h9 : r 9=[]) (h10 : r 10=[]) (h11 : r 11=[]) :
    program.eval (1002*(S+1)^3) ⟨.node,r⟩=
      some ⟨.halt,resultRegisters (witnessCount a b c t) [] r⟩ := by
  obtain ⟨cost,hcost,htrace⟩ := tree_eval t unique S a b c [] r (by simpa using input)
    (by simpa using size) cache work ha hb hc h4 h5 h6 h7 h8 h9 h10 h11
  have hhalt : program.eval (cost+2) ⟨.node,r⟩=
      some ⟨.halt,resultRegisters (witnessCount a b c t) [] r⟩ := by
    rw [htrace]
    simp [eval,step,program,resultRegisters,Function.update]
  have hbudget := query_budget S a b c t size haS hbS hcS
  have hpad := eval_add_fuel program (cost+2) (1002*(S+1)^3-(cost+2))
    ⟨.node,r⟩ ⟨.halt,resultRegisters (witnessCount a b c t) [] r⟩ hhalt
  simpa only [show cost+2+(1002*(S+1)^3-(cost+2))=1002*(S+1)^3 by omega] using hpad

theorem witnessCount_le_nodes (a b c : Nat) (t : Tree Nat) : witnessCount a b c t≤ nodeCount t := by
  have hhit (u : Tree Nat) : nodeHit a b c u≤ 1 := by unfold nodeHit; split_ifs <;> omega
  induction t with
  | tip x => exact hhit (.tip x)
  | fork l t hl ht => have h := hhit (.fork l t); simp only [witnessCount,nodeCount]; omega

def framedResult {K : Nat} (slot : Fin 15 → Fin (K+1)) (k : Nat)
    (r : RegisterFile K) : RegisterFile K :=
  Function.update (Function.update (Function.update (Function.update r (slot 0) [])
    (slot 12) []) (slot 13) []) (slot 14) (unary k++r (slot 14))

/-- Framed query execution preserves every caller register outside its four
explicit output/cache slots. The underlying program still uses only the
original finite push/pop instruction set. -/
theorem eval_query_saved {K : Nat} (slot : Fin 15 → Fin (K+1)) (hi : Function.Injective slot)
    (t : Tree Nat) (unique : (labels t).Nodup) (S a b c : Nat) (r : RegisterFile K)
    (input : r (slot 0)=outputCode t) (size : (outputCode t).length≤ S)
    (cache : (r (slot 12)).length≤ S) (work : (r (slot 13)).length≤ S)
    (haS : a≤ S) (hbS : b≤ S) (hcS : c≤ S)
    (ha : r (slot 1)=unary a) (hb : r (slot 2)=unary b) (hc : r (slot 3)=unary c)
    (clean : ∀ i : Fin 15,4≤ i.val → i.val≤ 11 → r (slot i)=[]) :
    (program.mapRegisters slot).eval (1002*(S+1)^3) ⟨.node,r⟩=
      some ⟨.halt,framedResult slot (witnessCount a b c t) r⟩ := by
  let small : RegisterFile 14 := fun i => r (slot i)
  have hembed : Function.extend slot small r=r := extend_registerFile_self slot hi r
  have hfinal : Function.extend slot (resultRegisters (witnessCount a b c t) [] small) r=
      framedResult slot (witnessCount a b c t) r := by
    unfold resultRegisters
    rw [← update_extend_registers slot hi,← update_extend_registers slot hi,
      ← update_extend_registers slot hi,← update_extend_registers slot hi,hembed]
    rfl
  have he := eval_query t unique S a b c small input size cache work haS hbS hcS ha hb hc
    (clean 4 (by decide) (by decide)) (clean 5 (by decide) (by decide))
    (clean 6 (by decide) (by decide)) (clean 7 (by decide) (by decide))
    (clean 8 (by decide) (by decide)) (clean 9 (by decide) (by decide))
    (clean 10 (by decide) (by decide)) (clean 11 (by decide) (by decide))
  have hh := eval_mapRegisters program slot hi r (1002*(S+1)^3) ⟨.node,small⟩
  rw [he] at hh
  simpa only [WordConfig.mapRegisters,hembed,hfinal,Option.map_some] using hh

end TreeWordQuery
end QuartetApprox
