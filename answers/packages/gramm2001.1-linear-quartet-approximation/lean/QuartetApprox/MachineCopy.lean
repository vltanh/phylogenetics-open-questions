module
public import QuartetApprox.MachineTape
@[expose] public section
namespace QuartetApprox

inductive CopyState (Q : Type) where
  | read
  | sourceEnd (b : Bool)
  | copyEnd (b : Bool)
  | backCopy
  | backSource
  | original (q : Q)
  deriving DecidableEq, Fintype

/-- A concrete finite-control copy macro: erase source bits one by one,
append them beyond the source separator, and hand the new word to P. -/
def copyThen {Q : Type} (P : FiniteControl Q) : FiniteControl (CopyState Q) where
  start := .read
  transition q symbol := match q,symbol with
    | .read,.bit b => some (.sourceEnd b,.blank,true)
    | .read,.blank => some (.original P.start,.blank,true)
    | .sourceEnd b,.bit a => some (.sourceEnd b,.bit a,true)
    | .sourceEnd b,.blank => some (.copyEnd b,.blank,true)
    | .copyEnd b,.bit a => some (.copyEnd b,.bit a,true)
    | .copyEnd b,.blank => some (.backCopy,.bit b,false)
    | .backCopy,.bit a => some (.backCopy,.bit a,false)
    | .backCopy,.blank => some (.backSource,.blank,false)
    | .backSource,.bit a => some (.backSource,.bit a,false)
    | .backSource,.blank => some (.read,.blank,true)
    | .original q,s => (P.transition q s).map (fun (r,w,d) => (.original r,w,d))

namespace copyThen
open FiniteControl
variable {Q : Type} (P : FiniteControl Q)

def readCfg (acc rest : List Bool) : FiniteControl.Cfg (CopyState Q) :=
  ⟨.read,List.replicate acc.length .blank,
    (rest.map Symbol.bit++Symbol.blank::acc.map Symbol.bit).headD .blank,
    (rest.map Symbol.bit++Symbol.blank::acc.map Symbol.bit).tail⟩

private theorem bit_right (q : CopyState Q) (hq : ∀ b,(copyThen P).transition q (.bit b)=some (q,.bit b,true))
    (xs : List Bool) (fuel : Nat) (left suffix : List Symbol) :
    (copyThen P).run (xs.length+fuel)
      ⟨q,left,(xs.map Symbol.bit++suffix).headD .blank,(xs.map Symbol.bit++suffix).tail⟩ =
    (copyThen P).run fuel ⟨q,xs.reverse.map Symbol.bit++left,suffix.headD .blank,suffix.tail⟩ := by
  have hs : ∀ s∈xs.map Symbol.bit,(copyThen P).transition q s=some (q,s,true) := by
    intro s hs
    obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hs
    exact hq b
  simpa only [List.length_map,List.map_reverse] using
    walk_right (copyThen P) q (xs.map Symbol.bit) hs fuel left suffix

private theorem bit_left (q : CopyState Q) (hq : ∀ b,(copyThen P).transition q (.bit b)=some (q,.bit b,false))
    (xs : List Bool) (fuel : Nat) (before right : List Symbol) :
    (copyThen P).run (xs.length+fuel)
      ⟨q,(xs.reverse.map Symbol.bit++before).tail,
        (xs.reverse.map Symbol.bit++before).headD .blank,right⟩ =
    (copyThen P).run fuel ⟨q,before.tail,before.headD .blank,xs.map Symbol.bit++right⟩ := by
  have hs : ∀ s∈xs.reverse.map Symbol.bit,(copyThen P).transition q s=some (q,s,false) := by
    intro s hs
    obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hs
    exact hq b
  simpa only [List.length_map,List.length_reverse,List.map_reverse,List.reverse_reverse] using
    walk_left (copyThen P) q (xs.reverse.map Symbol.bit) hs fuel before right

/-- One copied bit costs two full traversals of each remaining source/copy
segment and five boundary/write moves. -/
theorem cycle (acc rest : List Bool) (b : Bool) (fuel : Nat) :
    (copyThen P).run (2*rest.length+2*acc.length+5+fuel) (readCfg acc (b::rest)) =
      (copyThen P).run fuel (readCfg (acc++[b]) rest) := by
  let f₇ := fuel+1
  let f₆ := rest.length+f₇
  let f₅ := f₆+1
  let f₄ := acc.length+f₅
  let f₃ := f₄+1
  let f₂ := acc.length+f₃
  let f₁ := f₂+1
  let f₀ := rest.length+f₁
  have htime : 2*rest.length+2*acc.length+5+fuel=f₀+1 := by
    dsimp [f₀,f₁,f₂,f₃,f₄,f₅,f₆,f₇]; omega
  rw [htime]
  simp only [readCfg,List.map_cons,List.cons_append,List.headD_cons,List.tail_cons]
  rw [move_right (copyThen P) f₀ _ _ _ _ _ _ (by rfl)]
  change (copyThen P).run (rest.length+f₁) _=_
  rw [bit_right P (.sourceEnd b) (by intro a; rfl) rest f₁]
  simp only [List.headD_cons,List.tail_cons]
  rw [move_right (copyThen P) f₂ _ _ _ _ _ _ (by rfl)]
  change (copyThen P).run (acc.length+f₃) _=_
  have hacc := bit_right P (.copyEnd b) (by intro a; rfl) acc f₃
    (.blank::(rest.reverse.map Symbol.bit++.blank::List.replicate acc.length .blank)) []
  simp only [List.append_nil,List.headD_nil,List.tail_nil] at hacc
  rw [hacc]
  rw [move_left (copyThen P) f₄ _ _ _ _ _ _ (by rfl)]
  change (copyThen P).run (acc.length+f₅) _=_
  rw [bit_left P .backCopy (by intro a; rfl) acc f₅]
  simp only [List.headD_cons,List.tail_cons]
  rw [move_left (copyThen P) f₆ _ _ _ _ _ _ (by rfl)]
  change (copyThen P).run (rest.length+f₇) _=_
  rw [bit_left P .backSource (by intro a; rfl) rest f₇]
  simp only [List.replicate_succ,List.headD_cons,List.tail_cons]
  rw [move_right (copyThen P) fuel _ _ _ _ _ _ (by rfl)]
  simp only [readCfg,List.length_append,List.length_singleton,List.replicate_succ,
    List.map_append,List.map_cons,List.map_nil,List.append_assoc,List.singleton_append]

/-- Complete copying reaches the continuation on the copied word. All cells
to its left are blank; the source and its separator have been erased. -/
theorem complete (acc rest : List Bool) (fuel : Nat) :
    (copyThen P).run (rest.length*(2*(acc.length+rest.length)+3)+1+fuel) (readCfg acc rest) =
    (copyThen P).run fuel ⟨.original P.start,
      List.replicate (acc.length+rest.length+1) .blank,
      ((acc++rest).map Symbol.bit).headD .blank,((acc++rest).map Symbol.bit).tail⟩ := by
  induction rest generalizing acc with
  | nil =>
    simp only [List.length_nil,Nat.mul_zero,Nat.zero_mul,Nat.zero_add,List.append_nil,
      readCfg,List.map_nil,List.nil_append,List.headD_cons,List.tail_cons]
    rw [Nat.add_comm 1 fuel,move_right (copyThen P) fuel _ _ _ _ _ _ (by rfl)]
    simp only [Nat.add_zero,List.replicate_succ]
  | cons b rest ih =>
    have htime : (b::rest).length*(2*(acc.length+(b::rest).length)+3)+1+fuel =
        2*rest.length+2*acc.length+5+
          (rest.length*(2*((acc++[b]).length+rest.length)+3)+1+fuel) := by
      simp only [List.length_cons,List.length_append,List.length_singleton,List.length_nil]
      ring
    rw [htime,cycle,ih]
    simp only [List.length_append,List.length_singleton,List.map_append,List.map_cons,
      List.map_nil,List.singleton_append,List.append_assoc,List.append_nil,
      List.length_cons,List.length_nil,Nat.add_assoc]
    congr 4 <;> omega

/-- Continuation states have precisely the original tape semantics. -/
theorem original_run (fuel : Nat) (q : Q) (left : List Symbol) (here : Symbol) (right : List Symbol) :
    (copyThen P).run fuel ⟨.original q,left,here,right⟩ = P.run fuel ⟨q,left,here,right⟩ := by
  induction fuel generalizing q left here right with
  | zero => rfl
  | succ fuel ih =>
    simp only [FiniteControl.run,copyThen]
    cases h : P.transition q here with
    | none => rfl
    | some step =>
      rcases step with ⟨next,written,dir⟩
      cases dir with
      | false => simpa only [copyThen,Option.map_some] using ih next left.tail (left.headD .blank) (written::right)
      | true => simpa only [copyThen,Option.map_some] using ih next (written::left) (right.headD .blank) right.tail

/-- Destructive copying followed by P preserves P's result and adds exactly
2n²+3n+1 tape steps. This is a uniform finite-control simulation. -/
theorem initial_run (input : List Bool) (fuel : Nat) :
    (copyThen P).run (2*input.length^2+3*input.length+1+fuel)
      ⟨(copyThen P).start,[],(input.map Symbol.bit).headD .blank,(input.map Symbol.bit).tail⟩ =
    P.run fuel ⟨P.start,[],(input.map Symbol.bit).headD .blank,(input.map Symbol.bit).tail⟩ := by
  have hc := complete P [] input fuel
  simp only [List.length_nil,List.nil_append,Nat.zero_add] at hc
  rw [original_run] at hc
  have hleft := left_blank_padding P fuel P.start []
    ((input.map Symbol.bit).headD .blank) ((input.map Symbol.bit).tail) (input.length+1)
  simp only [List.nil_append] at hleft
  rw [hleft] at hc
  have htime : input.length*(2*input.length+3)+1+fuel=2*input.length^2+3*input.length+1+fuel := by ring
  rw [htime] at hc
  cases input with
  | nil => simpa only [readCfg,copyThen,List.map_nil,List.nil_append,List.headD_cons,List.tail_cons,
      List.headD_nil,List.tail_nil,List.length_nil,List.replicate_zero] using hc
  | cons b bs =>
    have hpad := right_blank_padding (copyThen P) (2*(b::bs).length^2+3*(b::bs).length+1+fuel)
      .read [] (.bit b) (bs.map Symbol.bit) 1
    simp only [readCfg,List.length_nil,List.replicate_zero,List.map_nil,List.map_cons,
      List.append_nil,List.cons_append,List.headD_cons,List.tail_cons] at hc
    simpa only [copyThen,List.map_cons,List.headD_cons,List.tail_cons] using hpad.symm.trans hc

/-- Compiling the copy/continuation control leaves the alphabet and machine
model unchanged. The prefix cost is quadratic in the explicit input length. -/
theorem executes {Q : Type} [Fintype Q] (P : FiniteControl Q)
    (input output : List Bool) (fuel : Nat)
    (h : P.run fuel ⟨P.start,[],(input.map Symbol.bit).headD .blank,
      (input.map Symbol.bit).tail⟩=some output) :
    QuartetApprox.executes (copyThen P).compile input output
      (2*input.length^2+3*input.length+1+fuel) := by
  apply FiniteControl.executes_of_run
  exact (initial_run P input fuel).trans h

end copyThen
namespace FiniteControl
/-- View an original machine as named finite control without changing a step. -/
def ofMachine (M : Machine) : FiniteControl (Fin (M.states+1)) :=
  ⟨0,M.transition⟩

theorem run_ofMachine (M : Machine) (fuel : Nat) (q : Fin (M.states+1))
    (left : List Symbol) (here : Symbol) (right : List Symbol) :
    (ofMachine M).run fuel ⟨q,left,here,right⟩=QuartetApprox.run M fuel ⟨q,left,here,right⟩ := by
  induction fuel generalizing q left here right with
  | zero => rfl
  | succ fuel ih =>
    simp only [FiniteControl.run,ofMachine,QuartetApprox.run]
    cases h : M.transition q here with
    | none => rfl
    | some step =>
      rcases step with ⟨next,written,dir⟩
      cases dir with
      | false => exact ih next left.tail (left.headD .blank) (written::right)
      | true => exact ih next (written::left) (right.headD .blank) right.tail
end FiniteControl

/-- Insert the concrete copy macro before an arbitrary original machine. -/
noncomputable def Machine.copyInput (M : Machine) : Machine :=
  (copyThen (FiniteControl.ofMachine M)).compile

theorem Machine.executes_copyInput (M : Machine) (input output : List Bool) (fuel : Nat)
    (h : executes M input output fuel) :
    executes M.copyInput input output (2*input.length^2+3*input.length+1+fuel) := by
  apply copyThen.executes
  rw [FiniteControl.run_ofMachine]
  exact h

/-- The concrete copying wrapper preserves a polynomial budget. -/
theorem Machine.executes_copyInput_poly (M : Machine) (input output : List Bool) (C d : Nat)
    (h : executes M input output (C*(input.length+1)^d)) :
    executes M.copyInput input output ((C+3)*(input.length+1)^(d+2)) := by
  have hp := M.executes_copyInput input output (C*(input.length+1)^d) h
  apply executes_mono _ _ _ _ _ ?_ hp
  let x := input.length+1
  have hx : 0 < x := by dsimp [x]; omega
  have hd : 1 ≤ x^d := Nat.one_le_pow d x hx
  have htwo : 1 ≤ x^2 := Nat.one_le_pow 2 x hx
  have hpre : 2*input.length^2+3*input.length+1 ≤ 3*x^2 := by
    dsimp [x]
    nlinarith
  have hm : C*x^d ≤ C*x^d*x^2 := by
    nlinarith [Nat.mul_le_mul_left (C*x^d) htwo]
  have hs : 3*x^2 ≤ 3*x^d*x^2 := by
    nlinarith [Nat.mul_le_mul_right (x^2) (Nat.mul_le_mul_left 3 hd)]
  change 2*input.length^2+3*input.length+1+C*x^d ≤ (C+3)*x^(d+2)
  calc
    _ ≤ 3*x^2+C*x^d := Nat.add_le_add_right hpre _
    _ ≤ 3*x^d*x^2+C*x^d*x^2 := Nat.add_le_add hs hm
    _ = _ := by rw [pow_add]; ring

end QuartetApprox
