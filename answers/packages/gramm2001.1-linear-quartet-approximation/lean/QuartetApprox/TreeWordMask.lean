module
public import QuartetApprox.TreeWordMaskLeaf
public import QuartetApprox.MachineWordSubroutine
@[expose] public section
namespace QuartetApprox
set_option maxRecDepth 4000
set_option synthInstance.maxSize 10000

abbrev TreeWordMaskEqualControl := WordProgram.BranchState TreeWordFlag.CompareControl
  (WordProgram.SequenceState (WordProgram.SequenceState Bool (WordProgram.SequenceState Bool Bool)) TreeWordFlagState)
abbrev TreeWordMaskLeafControl := WordProgram.SequenceState TreeWordLeafState
  (WordProgram.SequenceState TreeWordMaskEqualControl
    (WordProgram.SequenceState TreeWordMaskEqualControl (WordProgram.SequenceState TreeWordMaskEqualControl Bool)))
instance : DecidableEq TreeWordMaskLeafControl := by
  unfold TreeWordMaskLeafControl TreeWordMaskEqualControl
  infer_instance

inductive TreeWordMaskState where
  | start | node | fork | decrement | check | restore | leafReturn | halt
  | leaf (q : TreeWordMaskLeafControl)
  deriving DecidableEq

instance : Fintype TreeWordMaskState where
  elems := {.start,.node,.fork,.decrement,.check,.restore,.leafReturn,.halt} ∪
    Finset.univ.image .leaf
  complete q := by
    cases q <;> simp only [Finset.mem_union,Finset.mem_insert,Finset.mem_singleton,
      Finset.mem_image,Finset.mem_univ,true_and,TreeWordMaskState.leaf.injEq,
      exists_eq,or_true,true_or,eq_self]

namespace TreeWordMask
open WordProgram
open TreeWordRelabel (unary unary_zero unary_succ unary_length)

def program : WordProgram 11 TreeWordMaskState where
  start := .start
  code q := match q with
    | .start => .push 4 true .node
    | .node => .pop 0 .halt .fork (.leaf TreeWordMaskLeaf.program.start)
    | .fork => .push 4 true .node
    | .decrement => .pop 4 .halt .check .check
    | .check => .pop 4 .halt .restore .restore
    | .restore => .push 4 true .node
    | .leafReturn => .pop 0 .decrement .decrement .decrement
    | .halt => .halt
    | .leaf q => match TreeWordMaskLeaf.program.code q with
      | .halt => .push 0 false .leafReturn
      | cmd => cmd.mapState .leaf

/-- The three hit counters record all occurrences of the saved query labels. -/
def mark (a b c : Nat) : Tree Nat → RegisterFile 11 → RegisterFile 11
  | .tip x,r => TreeWordMaskLeaf.hit x c 7
      (TreeWordMaskLeaf.hit x b 6 (TreeWordMaskLeaf.hit x a 5 r))
  | .fork l t,r => mark a b c t (mark a b c l r)

@[simp] theorem mark_frame (a b c : Nat) (t : Tree Nat) (r : RegisterFile 11)
    (j : Fin 12) (h5 : j≠5) (h6 : j≠6) (h7 : j≠7) :
    mark a b c t r j=r j := by
  induction t generalizing r with
  | tip x => simp [mark,TreeWordMaskLeaf.hit_frame,h5,h6,h7]
  | fork l t hl ht => simp only [mark,ht,hl]

theorem mark_update (a b c : Nat) (t : Tree Nat) (r : RegisterFile 11)
    (j : Fin 12) (word : List Bool) (h5 : (5 : Fin 12)≠j)
    (h6 : (6 : Fin 12)≠j) (h7 : (7 : Fin 12)≠j) :
    mark a b c t (Function.update r j word)=Function.update (mark a b c t r) j word := by
  induction t generalizing r with
  | tip x =>
    simp only [mark,← TreeWordMaskLeaf.hit_update _ _ _ j _ word h5,
      ← TreeWordMaskLeaf.hit_update _ _ _ j _ word h6,
      ← TreeWordMaskLeaf.hit_update _ _ _ j _ word h7]
  | fork l t hl ht => simp only [mark,hl,ht]

def resultRegisters (a b c : Nat) (t : Tree Nat) (p : Nat) (tail : List Bool)
    (r : RegisterFile 11) : RegisterFile 11 :=
  Function.update (Function.update (mark a b c t r) 0 tail) 4 (unary p)

@[simp] theorem result_frame (a b c : Nat) (t : Tree Nat) (p : Nat) (tail : List Bool)
    (r : RegisterFile 11) (j : Fin 12) (h0 : j≠0) (h4 : j≠4)
    (h5 : j≠5) (h6 : j≠6) (h7 : j≠7) :
    resultRegisters a b c t p tail r j=r j := by
  simp [resultRegisters,Function.update_of_ne h0,Function.update_of_ne h4,
    mark_frame a b c t r j h5 h6 h7]

def clock (a b c : Nat) : Tree Nat → Nat
  | .tip x => TreeWordMaskLeaf.clock x a b c+3
  | .fork l r => clock a b c l+clock a b c r+4

/-- The concrete leaf body returns through two literal push/pop instructions. -/
theorem leaf_eval (x a b c : Nat) (tail : List Bool) (r : RegisterFile 11)
    (input : r 0=unary x++false::tail) (ha : r 1=unary a) (hb : r 2=unary b)
    (hc : r 3=unary c) (h8 : r 8=[]) (h9 : r 9=[]) (h10 : r 10=[]) (h11 : r 11=[]) :
    ∃ cost,cost≤TreeWordMaskLeaf.clock x a b c+1 ∧ ∀ future,
      program.eval (cost+future) ⟨.leaf TreeWordMaskLeaf.program.start,r⟩=
        program.eval future ⟨.decrement,TreeWordMaskLeaf.resultRegisters r x a b c tail⟩ := by
  obtain ⟨final,he,hr⟩ := TreeWordMaskLeaf.eval_leaf x a b c tail r input ha hb hc h8 h9 h10 h11
  obtain ⟨cost,hcost,hh⟩ := subroutine_eval TreeWordMaskLeaf.program program TreeWordMaskState.leaf
    .leafReturn .decrement 0 (by
      intro q
      simp only [program]
      cases TreeWordMaskLeaf.program.code q <;> rfl) rfl _ _ _ he
  refine ⟨cost,hcost,?_⟩
  intro future
  simpa only [WordConfig.mapState,hr] using hh future

theorem check_nonempty (p : Nat) (r : RegisterFile 11) (hp : r 4=unary (p+1)) (future : Nat) :
    program.eval (future+2) ⟨.check,r⟩=program.eval future ⟨.node,r⟩ := by
  have hrestore : Function.update (Function.update r (4 : Fin 12) (unary p)) 4 (unary (p+1))=r := by
    rw [Function.update_idem,← hp,Function.update_eq_self]
  rw [unary_succ] at hrestore
  simp only [eval,step,program,hp,unary_succ,Function.update_self,ite_true,hrestore]

theorem decrement_eval (p : Nat) (r : RegisterFile 11) (hp : r 4=unary (p+1)) (future : Nat) :
    program.eval (future+1) ⟨.decrement,r⟩=
      program.eval future ⟨.check,Function.update r 4 (unary p)⟩ := by
  simp only [eval,step,program,hp,unary_succ,ite_true]

theorem result_update (a b c : Nat) (t : Tree Nat) (p : Nat) (tail : List Bool)
    (r : RegisterFile 11) (input pending : List Bool) :
    resultRegisters a b c t p tail (Function.update (Function.update r 0 input) 4 pending)=
      resultRegisters a b c t p tail r := by
  simp only [resultRegisters,mark_update a b c t _ 4 _ (by decide) (by decide) (by decide),
    mark_update a b c t _ 0 _ (by decide) (by decide) (by decide)]
  funext j
  by_cases h4 : j=4
  · subst j; simp
  · by_cases h0 : j=0
    · subst j; simp [Function.update]
    · simp [Function.update,h4,h0]

theorem result_fork (a b c : Nat) (l t : Tree Nat) (p : Nat) (tail middle : List Bool)
    (r : RegisterFile 11) :
    resultRegisters a b c t p tail (resultRegisters a b c l (p+1) middle r)=
      resultRegisters a b c (.fork l t) p tail r := by
  unfold resultRegisters
  rw [mark_update a b c t _ 4 _ (by decide) (by decide) (by decide),
    mark_update a b c t _ 0 _ (by decide) (by decide) (by decide)]
  change Function.update (Function.update
    (Function.update (Function.update (mark a b c (.fork l t) r) 0 middle) 4 (unary (p+1))) 0 tail) 4 (unary p)=_
  funext j
  by_cases h4 : j=4
  · subst j; simp
  · by_cases h0 : j=0
    · subst j; simp [Function.update]
    · simp [Function.update,h4,h0]

/-- Parse one actual serialized subtree, accumulating its three label
counts and preserving all other saved caller registers. -/
theorem tree_eval (t : Tree Nat) (a b c p : Nat) (tail : List Bool) (r : RegisterFile 11)
    (input : r 0=outputCode t++tail) (pending : r 4=unary (p+1))
    (ha : r 1=unary a) (hb : r 2=unary b) (hc : r 3=unary c)
    (h8 : r 8=[]) (h9 : r 9=[]) (h10 : r 10=[]) (h11 : r 11=[]) :
    ∃ cost,cost≤clock a b c t ∧ ∀ future,
      program.eval (cost+future) ⟨.node,r⟩=
        program.eval future ⟨.check,resultRegisters a b c t p tail r⟩ := by
  induction t generalizing p tail r with
  | tip x =>
    let r' := Function.update r (0 : Fin 12) (unary x++false::tail)
    obtain ⟨cost,hcost,htrace⟩ := leaf_eval x a b c tail r' (by simp [r'])
      (by simpa [r',Function.update] using ha) (by simpa [r',Function.update] using hb)
      (by simpa [r',Function.update] using hc) (by simpa [r',Function.update] using h8)
      (by simpa [r',Function.update] using h9) (by simpa [r',Function.update] using h10)
      (by simpa [r',Function.update] using h11)
    let r'' := TreeWordMaskLeaf.resultRegisters r' x a b c tail
    have hpend : r'' 4=unary (p+1) := by
      simpa [r'',TreeWordMaskLeaf.resultRegisters,r',Function.update] using pending
    have hfinal : Function.update r'' (4 : Fin 12) (unary p)=
        resultRegisters a b c (.tip x) p tail r := by
      dsimp only [r'',TreeWordMaskLeaf.resultRegisters,r',resultRegisters,mark]
      simp only [Function.update_idem]
      rw [← TreeWordMaskLeaf.hit_update _ _ _ 0 _ tail (by decide),
        ← TreeWordMaskLeaf.hit_update _ _ _ 0 _ tail (by decide),
        ← TreeWordMaskLeaf.hit_update _ _ _ 0 _ tail (by decide)]
    refine ⟨cost+2,by simp only [clock]; omega,?_⟩
    intro future
    rw [show cost+2+future=(cost+(future+1))+1 by omega]
    have hstart : program.eval ((cost+(future+1))+1) ⟨.node,r⟩=
        program.eval (cost+(future+1)) ⟨.leaf TreeWordMaskLeaf.program.start,r'⟩ := by
      simp [eval,step,program,input,outputCode,TreeWordRelabel.unary,List.append_assoc,r']
    rw [hstart,htrace,decrement_eval p r'' hpend future,hfinal]
  | fork l t hl ht =>
    let r' := Function.update (Function.update r (0 : Fin 12) (outputCode l++(outputCode t++tail)))
      (4 : Fin 12) (unary ((p+1)+1))
    obtain ⟨costL,hcostL,hleft⟩ := hl (p+1) (outputCode t++tail) r'
      (by simp [r',Function.update]) (by simp [r'])
      (by simpa [r',Function.update] using ha) (by simpa [r',Function.update] using hb)
      (by simpa [r',Function.update] using hc) (by simpa [r',Function.update] using h8)
      (by simpa [r',Function.update] using h9) (by simpa [r',Function.update] using h10)
      (by simpa [r',Function.update] using h11)
    let s := resultRegisters a b c l (p+1) (outputCode t++tail) r'
    obtain ⟨costR,hcostR,hright⟩ := ht p tail s
      (by simp [s,resultRegisters,Function.update]) (by simp [s,resultRegisters])
      (by simpa [s,r',Function.update] using ha) (by simpa [s,r',Function.update] using hb)
      (by simpa [s,r',Function.update] using hc) (by simpa [s,r',Function.update] using h8)
      (by simpa [s,r',Function.update] using h9) (by simpa [s,r',Function.update] using h10)
      (by simpa [s,r',Function.update] using h11)
    have hpend : s 4=unary ((p+1)) := by simp [s,resultRegisters]
    have hfinal : resultRegisters a b c t p tail s=resultRegisters a b c (.fork l t) p tail r := by
      rw [show s=resultRegisters a b c l (p+1) (outputCode t++tail) r' from rfl,result_fork]
      exact result_update a b c (.fork l t) p tail r _ _
    refine ⟨costL+costR+4,by simp only [clock]; omega,?_⟩
    intro future
    rw [show costL+costR+4+future=(costL+((costR+future)+2))+2 by omega]
    have hstart : program.eval ((costL+((costR+future)+2))+2) ⟨.node,r⟩=
        program.eval (costL+((costR+future)+2)) ⟨.node,r'⟩ := by
      simp [eval,step,program,input,pending,outputCode,List.append_assoc,unary_succ,r',Function.update]
    rw [hstart,hleft,check_nonempty (p+0) s hpend (costR+future),hright,hfinal]

theorem unary_add (x y : Nat) : unary (x+y)=unary x++unary y := by
  exact List.replicate_add x y true

theorem hit_apply (x y : Nat) (flag j : Fin 12) (r : RegisterFile 11) :
    TreeWordMaskLeaf.hit x y flag r j=
      if j=flag ∧ x=y then true::r j else r j := by
  by_cases hxy : x=y <;> by_cases hj : j=flag <;>
    simp [TreeWordMaskLeaf.hit,hxy,hj,Function.update]

@[simp] theorem mark_first (a b c : Nat) (t : Tree Nat) (r : RegisterFile 11) :
    mark a b c t r 5=unary ((labels t).count a)++r 5 := by
  induction t generalizing r with
  | tip x =>
    by_cases hx : x=a <;>
      simp [mark,hit_apply,hx,labels,unary]
  | fork l t hl ht =>
    simp only [mark,ht,hl,labels,List.count_append]
    rw [show (labels l).count a+(labels t).count a=(labels t).count a+(labels l).count a by omega]
    rw [unary_add,List.append_assoc]

@[simp] theorem mark_second (a b c : Nat) (t : Tree Nat) (r : RegisterFile 11) :
    mark a b c t r 6=unary ((labels t).count b)++r 6 := by
  induction t generalizing r with
  | tip x =>
    by_cases hx : x=b <;>
      simp [mark,hit_apply,hx,labels,unary]
  | fork l t hl ht =>
    simp only [mark,ht,hl,labels,List.count_append]
    rw [show (labels l).count b+(labels t).count b=(labels t).count b+(labels l).count b by omega]
    rw [unary_add,List.append_assoc]

@[simp] theorem mark_third (a b c : Nat) (t : Tree Nat) (r : RegisterFile 11) :
    mark a b c t r 7=unary ((labels t).count c)++r 7 := by
  induction t generalizing r with
  | tip x =>
    by_cases hx : x=c <;>
      simp [mark,hit_apply,hx,labels,unary]
  | fork l t hl ht =>
    simp only [mark,ht,hl,labels,List.count_append]
    rw [show (labels l).count c+(labels t).count c=(labels t).count c+(labels l).count c by omega]
    rw [unary_add,List.append_assoc]

theorem clock_bound (a b c : Nat) (t : Tree Nat) :
    clock a b c t≤203*(a+b+c+1)*(outputCode t).length := by
  induction t with
  | tip x =>
    have h := TreeWordMaskLeaf.clock_bound x a b c
    simp only [clock,outputCode,List.length_cons,List.length_append,List.length_replicate,List.length_nil]
    nlinarith [Nat.zero_le (x*(a+b+c))]
  | fork l t hl ht =>
    simp only [clock,outputCode,List.length_cons,List.length_append]
    nlinarith

/-- Uniform finite-control subtree scan with a fixed polynomial word clock.
The input suffix, all query labels, and every caller register are specified
exactly; only the input, pending slot, and three hit counters change. -/
theorem eval_mask (t : Tree Nat) (a b c : Nat) (tail : List Bool) (r : RegisterFile 11)
    (input : r 0=outputCode t++tail) (pending : r 4=[])
    (ha : r 1=unary a) (hb : r 2=unary b) (hc : r 3=unary c)
    (h8 : r 8=[]) (h9 : r 9=[]) (h10 : r 10=[]) (h11 : r 11=[]) :
    program.eval (clock a b c t+3) ⟨.start,r⟩=
      some ⟨.halt,resultRegisters a b c t 0 tail r⟩ := by
  let r' := Function.update r (4 : Fin 12) (unary 1)
  obtain ⟨cost,hcost,htrace⟩ := tree_eval t a b c 0 tail r'
    (by simpa [r',Function.update] using input) (by simp [r'])
    (by simpa [r',Function.update] using ha) (by simpa [r',Function.update] using hb)
    (by simpa [r',Function.update] using hc) (by simpa [r',Function.update] using h8)
    (by simpa [r',Function.update] using h9) (by simpa [r',Function.update] using h10)
    (by simpa [r',Function.update] using h11)
  have hres : resultRegisters a b c t 0 tail r'=resultRegisters a b c t 0 tail r := by
    simpa only [Function.update_eq_self] using result_update a b c t 0 tail r (r 0) (unary 1)
  have hhalt : program.eval (cost+3) ⟨.start,r⟩=
      some ⟨.halt,resultRegisters a b c t 0 tail r⟩ := by
    rw [show cost+3=(cost+2)+1 by omega]
    have hstart : program.eval ((cost+2)+1) ⟨.start,r⟩=program.eval (cost+2) ⟨.node,r'⟩ := by
      simp [eval,step,program,pending,r',unary]
    rw [hstart,htrace,hres]
    simp [eval,step,program,resultRegisters,unary_zero]
  have hpad := eval_add_fuel program (cost+3) (clock a b c t-cost)
    ⟨.start,r⟩ ⟨.halt,resultRegisters a b c t 0 tail r⟩ hhalt
  simpa only [show cost+3+(clock a b c t-cost)=clock a b c t+3 by omega] using hpad

/-- The scan can be embedded into any fixed distinct caller registers. -/
theorem eval_mask_frame {K : Nat} (slot : Fin 12 → Fin (K+1)) (hi : Function.Injective slot)
    (frame : RegisterFile K) (t : Tree Nat) (a b c : Nat) (tail : List Bool) (r : RegisterFile 11)
    (input : r 0=outputCode t++tail) (pending : r 4=[])
    (ha : r 1=unary a) (hb : r 2=unary b) (hc : r 3=unary c)
    (h8 : r 8=[]) (h9 : r 9=[]) (h10 : r 10=[]) (h11 : r 11=[]) :
    (program.mapRegisters slot).eval (clock a b c t+3)
      ((⟨.start,r⟩ : WordConfig 11 TreeWordMaskState).mapRegisters slot frame)=
      some ((⟨.halt,resultRegisters a b c t 0 tail r⟩ : WordConfig 11 TreeWordMaskState).mapRegisters slot frame) := by
  rw [eval_mapRegisters program slot hi frame,eval_mask t a b c tail r input pending ha hb hc h8 h9 h10 h11]
  rfl

theorem clock_onLabels (n a b c : Nat) (t : Tree Nat) (valid : onLabels n t)
    (ha : a< n) (hb : b< n) (hc : c< n) :
    clock a b c t+3≤2000*(n+1)^3 := by
  have h := clock_bound a b c t
  have hcode := outputCode_polynomial n t valid
  have hfactor : 203*(a+b+c+1)≤609*(n+1) := by omega
  have hmul := Nat.mul_le_mul hfactor hcode
  nlinarith [show (n+1)^3=(n+1)*(n+1)^2 by ring]

end TreeWordMask
end QuartetApprox
