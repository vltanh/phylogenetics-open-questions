module
public import QuartetApprox.TreeCodec
public import QuartetApprox.MachineWordPrimitives
public import QuartetApprox.MachineWordRegisters
@[expose] public section
namespace QuartetApprox

@[simp] theorem update_vector4_0 (a b c d x : List Bool) :
    Function.update ![a,b,c,d] (0 : Fin 4) x=![x,b,c,d] := by
  funext i
  fin_cases i <;> simp
@[simp] theorem update_vector4_1 (a b c d x : List Bool) :
    Function.update ![a,b,c,d] (1 : Fin 4) x=![a,x,c,d] := by
  funext i
  fin_cases i <;> simp
@[simp] theorem update_vector4_2 (a b c d x : List Bool) :
    Function.update ![a,b,c,d] (2 : Fin 4) x=![a,b,x,d] := by
  funext i
  fin_cases i <;> simp
@[simp] theorem update_vector4_3 (a b c d x : List Bool) :
    Function.update ![a,b,c,d] (3 : Fin 4) x=![a,b,c,x] := by
  funext i
  fin_cases i <;> simp

inductive TreeWordRelabelState where
  | outer | forkEmit | leafEmit | compare | readLabel | longEmit | movedPush
  | shortStore | termEmit | insert | restLabel | restEmit | restore
  | restoreEmit (b : Bool)
  | reverse | revFalse | revTrue | prefixTerm | attachRead | attachBit | attachStore
  | leafPrefix | forkPrefix | restoreFinal
  | restoreFinalEmit (b : Bool)
  | halt
  deriving DecidableEq

instance : Fintype TreeWordRelabelState where
  elems := {.outer,.forkEmit,.leafEmit,.compare,.readLabel,.longEmit,.movedPush,
    .shortStore,.termEmit,.insert,.restLabel,.restEmit,.restore,.restoreEmit false,.restoreEmit true,
    .reverse,.revFalse,.revTrue,.prefixTerm,.attachRead,.attachBit,.attachStore,
    .leafPrefix,.forkPrefix,.restoreFinal,.restoreFinalEmit false,.restoreFinalEmit true,.halt}
  complete q := by
    cases q <;> simp

namespace TreeWordRelabel
open WordProgram

/-- Scan the literal serialized rooted output, expand every unary label around
the saved anchor, and attach that anchor. Only the original push/pop instructions
are used. Registers are input/output, anchor, moved anchor bits, reverse output. -/
def program : WordProgram 3 TreeWordRelabelState where
  start := .outer
  code q := match q with
    | .outer => .pop 0 .reverse .forkEmit .leafEmit
    | .forkEmit => .push 3 false .outer
    | .leafEmit => .push 3 true .compare
    | .compare => .pop 1 .insert .readLabel .readLabel
    | .readLabel => .pop 0 .halt .shortStore .longEmit
    | .longEmit => .push 3 true .movedPush
    | .movedPush => .push 2 true .compare
    | .shortStore => .push 2 true .termEmit
    | .termEmit => .push 3 false .restore
    | .insert => .push 3 true .restLabel
    | .restLabel => .pop 0 .halt .termEmit .restEmit
    | .restEmit => .push 3 true .restLabel
    | .restore => .pop 2 .outer (.restoreEmit false) (.restoreEmit true)
    | .restoreEmit b => .push 1 b .restore
    | .reverse => .pop 3 .prefixTerm .revFalse .revTrue
    | .revFalse => .push 0 false .reverse
    | .revTrue => .push 0 true .reverse
    | .prefixTerm => .push 0 false .attachRead
    | .attachRead => .pop 1 .leafPrefix .attachBit .attachBit
    | .attachBit => .push 0 true .attachStore
    | .attachStore => .push 2 true .attachRead
    | .leafPrefix => .push 0 true .forkPrefix
    | .forkPrefix => .push 0 false .restoreFinal
    | .restoreFinal => .pop 2 .halt (.restoreFinalEmit false) (.restoreFinalEmit true)
    | .restoreFinalEmit b => .push 1 b .restoreFinal
    | .halt => .halt

def unary (n : Nat) : List Bool := List.replicate n true

@[simp] theorem unary_zero : unary 0=[] := rfl
@[simp] theorem unary_succ (n : Nat) : unary (n+1)=true::unary n := by simp [unary,List.replicate_succ]
@[simp] theorem unary_length (n : Nat) : (unary n).length=n := by simp [unary]
@[simp] theorem unary_reverse (n : Nat) : (unary n).reverse=unary n := by simp [unary]
theorem unary_append (m n : Nat) : unary m++unary n=unary (m+n) := by
  exact (List.replicate_add m n true).symm

theorem unary_cons_append (x : Nat) (acc : List Bool) :
    unary x++true::acc=true::(unary x++acc) := by
  have hu : unary x++[true]=true::unary x := by
    rw [show [true]=unary 1 by rfl,unary_append,unary_succ]
  simpa only [List.append_assoc,List.singleton_append,List.cons_append,List.nil_append] using congrArg (fun w => w++acc) hu

theorem restore_eval (input : List Bool) (a moved : Nat) (acc : List Bool) (future : Nat) :
    program.eval (2*moved+1+future) ⟨.restore,![input,unary a,unary moved,acc]⟩=
      program.eval future ⟨.outer,![input,unary (moved+a),[],acc]⟩ := by
  have h := reverse_eval program .restore .outer (.restoreEmit false) (.restoreEmit true) 2 1 (by decide)
    rfl rfl rfl (unary moved) ![input,unary a,unary moved,acc] rfl future
  have hregs : Function.update (Function.update (![input,unary a,unary moved,acc] : RegisterFile 3) 2 []) 1
      ((unary moved).reverse++ (![input,unary a,unary moved,acc] : RegisterFile 3) 1)=
      ![input,unary (moved+a),[],acc] := by
    funext i
    fin_cases i <;> simp [Function.update,unary_append]
  simpa only [unary_length,hregs] using h

theorem restLabel_eval (x : Nat) (tail anchor moved acc : List Bool) (future : Nat) :
    program.eval (2*x+1+future) ⟨.restLabel,![(unary x++false::tail),anchor,moved,acc]⟩=
      program.eval future ⟨.termEmit,![tail,anchor,moved,unary x++acc]⟩ := by
  induction x generalizing acc with
  | zero =>
    simp only [unary_zero,List.nil_append]
    rw [show 2*(0:Nat)+1+future=future+1 by omega]
    simp [eval,step,program]
  | succ x ih =>
    rw [show 2*(x+1)+1+future=(2*x+1+future)+2 by omega]
    have hs : program.eval ((2*x+1+future)+2)
        ⟨.restLabel,![(unary (x+1)++false::tail),anchor,moved,acc]⟩=
        program.eval (2*x+1+future) ⟨.restLabel,![(unary x++false::tail),anchor,moved,true::acc]⟩ := by
      simp [unary_succ,eval,step,program]
    rw [hs,ih]
    simp only [unary_succ,List.cons_append,unary_cons_append]

def compareClock : Nat → Nat → Nat → Nat
  | 0,x,k => 2*x+2*k+5
  | _+1,0,k => 2*k+7
  | a+1,x+1,k => compareClock a x (k+1)+4

theorem compareClock_bound (a x k : Nat) : compareClock a x k≤6*(a+x+k+1) := by
  induction a generalizing x k with
  | zero => simp only [compareClock]; omega
  | succ a ih =>
    cases x with
    | zero => simp only [compareClock]; omega
    | succ x =>
      have h := ih x (k+1)
      simp only [compareClock]
      omega

theorem termEmit_eval (input anchor moved acc : List Bool) (future : Nat) :
    program.eval (future+1) ⟨.termEmit,![input,anchor,moved,acc]⟩=
      program.eval future ⟨.restore,![input,anchor,moved,false::acc]⟩ := by
  simp [eval,step,program]

theorem compare_zero_start (input moved acc : List Bool) (future : Nat) :
    program.eval (future+2) ⟨.compare,![input,[],moved,acc]⟩=
      program.eval future ⟨.restLabel,![input,[],moved,true::acc]⟩ := by
  simp [eval,step,program]

theorem compare_succ_zero_start (a k : Nat) (tail acc : List Bool) (future : Nat) :
    program.eval (future+4) ⟨.compare,![(false::tail),unary (a+1),unary k,acc]⟩=
      program.eval future ⟨.restore,![tail,unary a,unary (k+1),false::acc]⟩ := by
  simp [eval,step,program,unary_succ]

theorem compare_succ_succ_start (a x k : Nat) (tail acc : List Bool) (future : Nat) :
    program.eval (future+4) ⟨.compare,![(unary (x+1)++false::tail),unary (a+1),unary k,acc]⟩=
      program.eval future ⟨.compare,![(unary x++false::tail),unary a,unary (k+1),true::acc]⟩ := by
  simp [eval,step,program,unary_succ]

theorem expandAnchor_succ_succ (a x : Nat) : expandAnchor (a+1) (x+1)=expandAnchor a x+1 := by
  unfold expandAnchor
  split_ifs <;> omega

/-- The concrete unary comparison/expansion loop restores the saved anchor
exactly, while expanding one original unary leaf label. -/
theorem compare_eval (a x k : Nat) (tail acc : List Bool) (future : Nat) :
    program.eval (compareClock a x k+future)
        ⟨.compare,![(unary x++false::tail),unary a,unary k,acc]⟩=
      program.eval future ⟨.outer,![tail,unary (a+k),[],
        (unary (expandAnchor a x)++[false]).reverse++acc]⟩ := by
  induction a generalizing x k acc with
  | zero =>
    rw [show compareClock 0 x k+future=(2*x+1+((2*k+1+future)+1))+2 by simp only [compareClock]; omega]
    simp only [unary_zero]
    rw [compare_zero_start,restLabel_eval,termEmit_eval]
    have hr := restore_eval tail 0 k (false::(unary x++true::acc)) future
    simp only [unary_zero] at hr
    rw [hr]
    simp [expandAnchor,List.reverse_append,List.cons_append,unary_succ,unary_cons_append]
  | succ a ih =>
    cases x with
    | zero =>
      rw [show compareClock (a+1) 0 k+future=(2*(k+1)+1+future)+4 by simp only [compareClock]; omega]
      simp only [unary_zero,List.nil_append]
      rw [compare_succ_zero_start,restore_eval]
      have hanchor : k+1+a=(a+1)+k := by omega
      simp [expandAnchor,hanchor]
    | succ x =>
      rw [show compareClock (a+1) (x+1) k+future=(compareClock a x (k+1)+future)+4 by simp only [compareClock]; omega]
      rw [compare_succ_succ_start,ih x (k+1) (true::acc)]
      have hanchor : a+(k+1)=(a+1)+k := by omega
      simp only [hanchor,expandAnchor_succ_succ,List.reverse_append,unary_reverse,
        unary_succ,List.reverse_cons,List.reverse_nil,List.nil_append,List.cons_append,
        List.append_assoc,unary_cons_append]

def treeClock (a : Nat) : Tree Nat → Nat
  | .tip x => compareClock a x 0+2
  | .fork l r => treeClock a l+treeClock a r+2

theorem leaf_start (a x : Nat) (tail acc : List Bool) (future : Nat) :
    program.eval (future+2) ⟨.outer,![(outputCode (.tip x)++tail),unary a,[],acc]⟩=
      program.eval future ⟨.compare,![(unary x++false::tail),unary a,[],true::acc]⟩ := by
  simp [eval,step,program,outputCode,unary,List.append_assoc]

theorem fork_start (a : Nat) (l r : Tree Nat) (tail acc : List Bool) (future : Nat) :
    program.eval (future+2) ⟨.outer,![(outputCode (.fork l r)++tail),unary a,[],acc]⟩=
      program.eval future ⟨.outer,![(outputCode l++outputCode r++tail),unary a,[],false::acc]⟩ := by
  simp [eval,step,program,outputCode,List.append_assoc]

/-- The literal program expands every unary leaf label of an actual tree,
preserving its shape and the unconsumed input stream. -/
theorem tree_eval (a : Nat) (t : Tree Nat) (tail acc : List Bool) (future : Nat) :
    program.eval (treeClock a t+future) ⟨.outer,![(outputCode t++tail),unary a,[],acc]⟩=
      program.eval future ⟨.outer,![tail,unary a,[],
        (outputCode (substitute (fun x => .tip (expandAnchor a x)) t)).reverse++acc]⟩ := by
  induction t generalizing tail acc future with
  | tip x =>
    rw [show treeClock a (.tip x)+future=(compareClock a x 0+future)+2 by simp only [treeClock]; omega,leaf_start]
    have h := compare_eval a x 0 tail (true::acc) future
    simp only [unary_zero,Nat.add_zero] at h
    rw [h]
    simp [substitute,outputCode,unary,List.reverse_cons,List.append_assoc]
  | fork l r hl hr =>
    rw [show treeClock a (.fork l r)+future=(treeClock a l+(treeClock a r+future))+2 by simp only [treeClock]; omega,fork_start]
    simp only [List.append_assoc]
    rw [hl (outputCode r++tail) (false::acc) (treeClock a r+future),
      hr tail ((outputCode (substitute (fun x => .tip (expandAnchor a x)) l)).reverse++false::acc) future]
    simp only [substitute,outputCode,List.reverse_cons,List.reverse_append,List.append_assoc,List.singleton_append]

theorem treeClock_bound (a : Nat) (t : Tree Nat) :
    treeClock a t≤8*(outputCode t).length+6*a*(labels t).length := by
  induction t with
  | tip x =>
    have h := compareClock_bound a x 0
    simp only [treeClock,outputCode,labels,List.length_cons,List.length_nil,List.length_append,List.length_replicate]
    nlinarith
  | fork l r hl hr =>
    simp only [treeClock,outputCode,labels,List.length_cons,List.length_append]
    nlinarith

theorem expandedCode_length (a : Nat) (t : Tree Nat) :
    (outputCode (substitute (fun x => .tip (expandAnchor a x)) t)).length≤
      (outputCode t).length+(labels t).length := by
  induction t with
  | tip x =>
    have hx : expandAnchor a x≤ x+1 := by unfold expandAnchor; split_ifs <;> omega
    simp only [substitute,outputCode,labels,List.length_cons,List.length_nil,List.length_append,List.length_replicate]
    omega
  | fork l r hl hr =>
    simp only [substitute,outputCode,labels,List.length_cons,List.length_append]
    omega

theorem reverseOutput_eval (word anchor : List Bool) (future : Nat) :
    program.eval (2*word.length+1+future) ⟨.reverse,![[],anchor,[],word]⟩=
      program.eval future ⟨.prefixTerm,![word.reverse,anchor,[],[]]⟩ := by
  have h := reverse_eval program .reverse .prefixTerm .revFalse .revTrue 3 0 (by decide)
    rfl rfl rfl word ![[],anchor,[],word] rfl future
  have hregs : Function.update (Function.update (![[ ],anchor,[],word] : RegisterFile 3) 3 []) 0
      (word.reverse++ (![[ ],anchor,[],word] : RegisterFile 3) 0)=![word.reverse,anchor,[],[]] := by
    funext i
    fin_cases i <;> simp [Function.update]
  simpa only [hregs] using h

theorem restoreFinal_eval (input : List Bool) (a moved : Nat) (future : Nat) :
    program.eval (2*moved+1+future) ⟨.restoreFinal,![input,unary a,unary moved,[]]⟩=
      program.eval future ⟨.halt,![input,unary (moved+a),[],[]]⟩ := by
  have h := reverse_eval program .restoreFinal .halt (.restoreFinalEmit false) (.restoreFinalEmit true) 2 1 (by decide)
    rfl rfl rfl (unary moved) ![input,unary a,unary moved,[]] rfl future
  have hregs : Function.update (Function.update (![input,unary a,unary moved,[]] : RegisterFile 3) 2 []) 1
      ((unary moved).reverse++ (![input,unary a,unary moved,[]] : RegisterFile 3) 1)=![input,unary (moved+a),[],[]] := by
    funext i
    fin_cases i <;> simp [Function.update,unary_append]
  simpa only [unary_length,hregs] using h

theorem attachRead_eval (a k : Nat) (word : List Bool) (future : Nat) :
    program.eval (3*a+1+future) ⟨.attachRead,![word,unary a,unary k,[]]⟩=
      program.eval future ⟨.leafPrefix,![unary a++word,[],unary (a+k),[]]⟩ := by
  induction a generalizing k word with
  | zero =>
    simp only [unary_zero,List.nil_append,Nat.zero_add]
    rw [show 3*(0:Nat)+1+future=future+1 by omega]
    simp [eval,step,program]
  | succ a ih =>
    rw [show 3*(a+1)+1+future=(3*a+1+future)+3 by omega]
    have hs : program.eval ((3*a+1+future)+3) ⟨.attachRead,![word,unary (a+1),unary k,[]]⟩=
        program.eval (3*a+1+future) ⟨.attachRead,![true::word,unary a,unary (k+1),[]]⟩ := by
      simp [eval,step,program,unary_succ]
    rw [hs,ih]
    have hanchor : a+(k+1)=(a+1)+k := by omega
    simp only [hanchor,unary_succ,List.cons_append,unary_cons_append]

theorem prefixTerm_eval (a : Nat) (word : List Bool) (future : Nat) :
    program.eval (future+1) ⟨.prefixTerm,![word,unary a,[],[]]⟩=
      program.eval future ⟨.attachRead,![false::word,unary a,[],[]]⟩ := by
  simp [eval,step,program]

theorem leafPrefix_eval (word anchor moved : List Bool) (future : Nat) :
    program.eval (future+2) ⟨.leafPrefix,![word,anchor,moved,[]]⟩=
      program.eval future ⟨.restoreFinal,![false::true::word,anchor,moved,[]]⟩ := by
  simp [eval,step,program]

theorem attach_eval (a : Nat) (word : List Bool) :
    program.eval (5*a+6) ⟨.prefixTerm,![word,unary a,[],[]]⟩=
      some ⟨.halt,![(false::true::(unary a++false::word)),unary a,[],[]]⟩ := by
  rw [show 5*a+6=(3*a+1+((2*a+1+1)+2))+1 by omega,prefixTerm_eval]
  have hscan := attachRead_eval a 0 (false::word) ((2*a+1+1)+2)
  simp only [unary_zero,Nat.add_zero] at hscan
  rw [hscan,leafPrefix_eval]
  have hrestore := restoreFinal_eval (false::true::(unary a++false::word)) 0 a 1
  simp only [unary_zero,Nat.add_zero] at hrestore
  rw [hrestore]
  rfl

theorem outer_end (anchor moved acc : List Bool) (future : Nat) :
    program.eval (future+1) ⟨.outer,![[],anchor,moved,acc]⟩=
      program.eval future ⟨.reverse,![[],anchor,moved,acc]⟩ := by
  simp [eval,step,program]

def totalClock (a : Nat) (t : Tree Nat) : Nat :=
  treeClock a t+2*(outputCode (substitute (fun x => .tip (expandAnchor a x)) t)).length+5*a+8

/-- Complete literal output conversion: expand every old label, attach the
chosen anchor, preserve its saved unary value, and clear both work registers. -/
theorem eval_relabel (a : Nat) (t : Tree Nat) :
    program.eval (totalClock a t) ⟨.outer,![(outputCode t),unary a,[],[]]⟩=
      some ⟨.halt,![(outputCode (.fork (.tip a) (substitute (fun x => .tip (expandAnchor a x)) t))),unary a,[],[]]⟩ := by
  let code := outputCode (substitute (fun x => .tip (expandAnchor a x)) t)
  have htree := tree_eval a t [] [] (2*code.length+5*a+8)
  simp only [List.append_nil] at htree
  have hclock : totalClock a t=treeClock a t+(2*code.length+5*a+8) := by dsimp [totalClock,code]; omega
  rw [hclock,htree]
  rw [show 2*code.length+5*a+8=(2*code.length+1+(5*a+6))+1 by omega,outer_end]
  have hreverse := reverseOutput_eval code.reverse (unary a) (5*a+6)
  simp only [List.length_reverse,List.reverse_reverse] at hreverse
  rw [hreverse,attach_eval]
  simp only [code,outputCode,unary,List.cons_append,List.append_assoc,List.nil_append]

theorem totalClock_polynomial (n a : Nat) (ha : a< n) (t : Tree Nat) (valid : onLabels (n-1) t) :
    totalClock a t≤60*(n+1)^2 := by
  have htree := treeClock_bound a t
  have hexpanded := expandedCode_length a t
  have hcode := outputCode_polynomial (n-1) t valid
  have hpower : ((n-1)+1)^2≤(n+1)^2 := Nat.pow_le_pow_left (by omega) 2
  have hcode' : (outputCode t).length≤3*(n+1)^2 := hcode.trans (Nat.mul_le_mul_left 3 hpower)
  have hlen : (labels t).length=n-1 := by simpa using valid.length_eq
  rw [hlen] at htree hexpanded
  have hprod : a*(n-1)≤ n*n := Nat.mul_le_mul (by omega) (Nat.sub_le n 1)
  dsimp [totalClock]
  nlinarith

/-- A uniform quadratic word clock for converting every valid rooted call
output, using the actual original serialization and a dynamic saved anchor. -/
theorem eval_relabel_poly (n a : Nat) (ha : a< n) (t : Tree Nat) (valid : onLabels (n-1) t) :
    program.eval (60*(n+1)^2) ⟨.outer,![(outputCode t),unary a,[],[]]⟩=
      some ⟨.halt,![(outputCode (.fork (.tip a) (substitute (fun x => .tip (expandAnchor a x)) t))),unary a,[],[]]⟩ := by
  have h := eval_add_fuel program (totalClock a t) (60*(n+1)^2-totalClock a t) _ _ (eval_relabel a t)
  simpa only [Nat.add_sub_of_le (totalClock_polynomial n a ha t valid)] using h

theorem eval_relabel_frame {K : Nat} (slot : Fin 4 → Fin (K+1)) (hi : Function.Injective slot)
    (frame : RegisterFile K) (n a : Nat) (ha : a< n) (t : Tree Nat) (valid : onLabels (n-1) t) :
    (program.mapRegisters slot).eval (60*(n+1)^2)
      ((⟨.outer,![(outputCode t),unary a,[],[]]⟩ : WordConfig 3 TreeWordRelabelState).mapRegisters slot frame)=
      some ((⟨.halt,![(outputCode (.fork (.tip a) (substitute (fun x => .tip (expandAnchor a x)) t))),unary a,[],[]]⟩ :
        WordConfig 3 TreeWordRelabelState).mapRegisters slot frame) := by
  rw [eval_mapRegisters program slot hi frame,eval_relabel_poly n a ha t valid]
  rfl

end TreeWordRelabel
end QuartetApprox
