module
public import QuartetApprox.MachineShift
@[expose] public section
namespace QuartetApprox

/-- The encoded file with its final separator removed. -/
def registerBody : List (List Bool) → List Symbol
  | [] => []
  | [word] => word.map Symbol.bit
  | word::next::rest => word.map Symbol.bit++.blank::registerBody (next::rest)

theorem registerBody_append_blank (words : List (List Bool)) (hne : words≠[]) :
    registerBody words++[.blank]=registerTape words := by
  induction words with
  | nil => exact False.elim (hne rfl)
  | cons word words ih =>
    cases words with
    | nil => simp only [registerBody,registerTape,List.append_nil]
    | cons next rest =>
      simp only [registerBody,List.append_assoc,List.cons_append,ih (by simp),registerTape]

inductive PopState (K : Nat) (Q : Type) where
  | read
  | pull (remaining : Fin (K+1))
  | put (remaining : Fin (K+1)) (s : Symbol)
  | advance (remaining : Fin (K+1))
  | lastPut
  | lastBack
  | original (q : Q)
  deriving DecidableEq,Fintype

/-- Remove the first bit of a nonempty first register. Subsequent symbols
shift left via a one-cell hole. The finite counter recognizes the final
separator, including when intermediate registers are empty. -/
def popRegisters {Q : Type} (K : Nat) (entry : Fin (K+1)) (P : FiniteControl Q) :
    FiniteControl (PopState K Q) where
  start := .read
  transition q s := match q with
    | .read => match s with
      | .blank => none
      | .bit _ => some (.pull entry,.blank,true)
    | .pull remaining =>
      if remaining.val=0 then none else match s with
      | .bit b => some (.put remaining (.bit b),.bit b,false)
      | .blank => if remaining.val=1 then some (.lastPut,.blank,false)
        else some (.put ⟨remaining.val-1,by omega⟩ .blank,.blank,false)
    | .put remaining written => some (.advance remaining,written,true)
    | .advance remaining => some (.pull remaining,.blank,true)
    | .lastPut => some (.lastBack,.blank,true)
    | .lastBack => some (.original P.start,.blank,false)
    | .original q => (P.transition q s).map (fun (q,w,d) => (.original q,w,d))

namespace popRegisters
open FiniteControl
variable {Q : Type} (K : Nat) (entry : Fin (K+1)) (P : FiniteControl Q)

theorem original_run (fuel : Nat) (q : Q) (left : List Symbol) (here : Symbol) (right : List Symbol) :
    (popRegisters K entry P).run fuel ⟨.original q,left,here,right⟩=
      P.run fuel ⟨q,left,here,right⟩ := by
  induction fuel generalizing q left here right with
  | zero => rfl
  | succ fuel ih =>
    simp only [FiniteControl.run,popRegisters]
    cases ht : P.transition q here with
    | none => rfl
    | some step =>
      rcases step with ⟨next,written,dir⟩
      cases dir with
      | false => simpa only [popRegisters,Option.map_some] using ih next left.tail (left.headD .blank) (written::right)
      | true => simpa only [popRegisters,Option.map_some] using ih next (written::left) (right.headD .blank) right.tail

/-- Moving a bit through the hole takes exactly three original tape steps. -/
theorem bits (word : List Bool) (r : Fin (K+1)) (hr : r.val≠0)
    (fuel : Nat) (left suffix : List Symbol) :
    (popRegisters K entry P).run (3*word.length+fuel)
      ⟨.pull r,.blank::left,(word.map Symbol.bit++suffix).headD .blank,
        (word.map Symbol.bit++suffix).tail⟩ =
    (popRegisters K entry P).run fuel
      ⟨.pull r,.blank::(word.reverse.map Symbol.bit++left),suffix.headD .blank,suffix.tail⟩ := by
  induction word generalizing left with
  | nil => simp only [List.length_nil,Nat.mul_zero,Nat.zero_add,List.map_nil,List.nil_append,List.reverse_nil]
  | cons b bs ih =>
    have ht : (popRegisters K entry P).transition (.pull r) (.bit b)=
        some (.put r (.bit b),.bit b,false) := by simp only [popRegisters,hr,ite_false]
    have htime : 3*(b::bs).length+fuel=((3*bs.length+fuel+1)+1)+1 := by simp; omega
    rw [htime]
    simp only [List.map_cons,List.cons_append,List.headD_cons,List.tail_cons]
    rw [move_left (popRegisters K entry P) _ _ _ _ _ _ _ ht]
    simp only [List.headD_cons,List.tail_cons]
    rw [move_right (popRegisters K entry P) _ _ _ _ _ _ _ (by rfl)]
    simp only [List.headD_cons,List.tail_cons]
    rw [move_right (popRegisters K entry P) _ _ _ _ _ _ _ (by rfl),ih]
    simp only [List.reverse_cons,List.map_append,List.map_cons,List.map_nil,List.append_assoc,List.singleton_append]

/-- Shift a complete register suffix into a one-cell hole and stop at the
new final separator. No right-side data beyond that file is assumed. -/
theorem pull_complete (words : List (List Bool)) (hne : words≠[]) (bound : words.length ≤ K)
    (fuel : Nat) (left : List Symbol) :
    (popRegisters K entry P).run (3*(registerTape words).length+fuel)
      ⟨.pull ⟨words.length,by omega⟩,.blank::left,(registerTape words).headD .blank,
        (registerTape words).tail⟩ =
    P.run fuel ⟨P.start,(registerBody words).reverse++left,.blank,[.blank]⟩ := by
  induction words generalizing left with
  | nil => exact False.elim (hne rfl)
  | cons word words ih =>
    let r : Fin (K+1) := ⟨(word::words).length,by omega⟩
    have hr : r.val≠0 := by simp [r]
    have htime : 3*(registerTape (word::words)).length+fuel=
        3*word.length+(3*(registerTape words).length+fuel+3) := by
      simp only [registerTape,List.length_append,List.length_map,List.length_cons]; omega
    rw [htime]
    change (popRegisters K entry P).run (3*word.length+(3*(registerTape words).length+fuel+3))
      ⟨.pull r,.blank::left,(word.map Symbol.bit++.blank::registerTape words).headD .blank,
        (word.map Symbol.bit++.blank::registerTape words).tail⟩=_
    rw [bits K entry P word r hr]
    simp only [List.headD_cons,List.tail_cons]
    cases words with
    | nil =>
      have ht : (popRegisters K entry P).transition (.pull r) .blank=some (.lastPut,.blank,false) := by
        simp [popRegisters,r]
      simp only [registerTape,List.length_nil,Nat.mul_zero,Nat.zero_add]
      rw [show fuel+3=((fuel+1)+1)+1 by omega,
        move_left (popRegisters K entry P) _ _ _ _ _ _ _ ht]
      simp only [List.headD_cons,List.tail_cons]
      rw [move_right (popRegisters K entry P) _ _ _ _ _ _ _ (by rfl)]
      simp only [List.headD_cons,List.tail_cons]
      rw [move_left (popRegisters K entry P) _ _ _ _ _ _ _ (by rfl),original_run]
      simp only [registerBody,List.headD_cons,List.tail_cons,List.map_reverse]
    | cons next rest =>
      have hb : (next::rest).length ≤ K := by simp only [List.length_cons] at bound ⊢; omega
      let r' : Fin (K+1) := ⟨(next::rest).length,by omega⟩
      have ht : (popRegisters K entry P).transition (.pull r) .blank=
          some (.put r' .blank,.blank,false) := by simp [popRegisters,r,r']
      rw [show 3*(registerTape (next::rest)).length+fuel+3=
          ((3*(registerTape (next::rest)).length+fuel+1)+1)+1 by omega,
        move_left (popRegisters K entry P) _ _ _ _ _ _ _ ht]
      simp only [List.headD_cons,List.tail_cons]
      rw [move_right (popRegisters K entry P) _ _ _ _ _ _ _ (by rfl)]
      simp only [List.headD_cons,List.tail_cons]
      rw [move_right (popRegisters K entry P) _ _ _ _ _ _ _ (by rfl),ih (by simp) hb]
      simp only [registerBody,List.reverse_append,List.reverse_cons,List.append_assoc,
        List.map_reverse,List.cons_append,List.nil_append]

end popRegisters

/-- Complete first-register pop: the left shift is followed by exact counted
return to the first register. -/
def popFirst {Q : Type} (K : Nat) (entry : Fin (K+1)) (P : FiniteControl Q) :
    FiniteControl (PopState K (ReturnState K Q)) :=
  popRegisters K entry (returnRegisters K entry P)

namespace popFirst
open FiniteControl
variable {Q : Type} (K : Nat) (entry : Fin (K+1)) (P : FiniteControl Q)

/-- Removing one leading bit preserves all other registers and returns to
register zero. Cost is four times the new encoded file length plus two. -/
theorem complete (b : Bool) (word : List Bool) (words : List (List Bool))
    (he : entry.val=(word::words).length) (fuel : Nat) :
    (popFirst K entry P).run (4*(registerTape (word::words)).length+2+fuel)
      ⟨(popFirst K entry P).start,[],(registerTape ((b::word)::words)).headD Symbol.blank,
        (registerTape ((b::word)::words)).tail⟩=
    P.run fuel ⟨P.start,[],(registerTape (word::words)).headD Symbol.blank,
      (registerTape (word::words)).tail⟩ := by
  have bound : (word::words).length ≤ K := by have hh := entry.isLt; omega
  have heq : entry=⟨(word::words).length,by omega⟩ := Fin.ext he
  let new := registerTape (word::words)
  let R := returnRegisters K entry P
  let S := popRegisters K entry R
  have hn : new≠[] := by
    intro h
    have hh := congrArg List.length h
    simp only [new,registerTape_length,List.length_cons,List.length_nil] at hh
    omega
  have hrev : new.reverse=Symbol.blank::(registerBody (word::words)).reverse := by
    have h := congrArg List.reverse (registerBody_append_blank (word::words) (by simp))
    simpa only [List.reverse_append,List.reverse_cons,List.reverse_nil,List.nil_append,List.cons_append] using h.symm
  have hs := popRegisters.pull_complete K entry R (word::words) (by simp) bound
    (new.length+1+fuel) []
  have hr := returnRegisters.complete K entry P (word::words) bound fuel [] [Symbol.blank]
  simp only [List.append_nil,List.nil_append] at hs hr
  rw [hrev] at hr
  simp only [List.cons_append,List.headD_cons,List.tail_cons] at hr
  have hpad := left_blank_padding R (new.length+1+fuel)
    (.scan ⟨(word::words).length,by omega⟩) (registerBody (word::words)).reverse Symbol.blank [Symbol.blank] 1
  simp only [List.replicate_succ,List.replicate_zero] at hpad
  have hout : P.run fuel ⟨P.start,[Symbol.blank],(new++[Symbol.blank]).headD Symbol.blank,(new++[Symbol.blank]).tail⟩=
      P.run fuel ⟨P.start,[],new.headD Symbol.blank,new.tail⟩ := by
    have hl := left_blank_padding P fuel P.start [] ((new++[Symbol.blank]).headD Symbol.blank)
      ((new++[Symbol.blank]).tail) 1
    have ht := right_word_padding P fuel P.start [] new hn 1
    simp only [List.nil_append,List.replicate_succ,List.replicate_zero] at hl ht
    exact hl.trans ht
  have hstart : R.start=.scan ⟨(word::words).length,by omega⟩ :=
    congrArg ReturnState.scan heq
  rw [hstart] at hs
  have hstate : (PopState.pull entry : PopState K (ReturnState K Q))=
      .pull ⟨(word::words).length,by omega⟩ := congrArg PopState.pull heq
  rw [← hstate] at hs
  have hh := hs.trans (hpad.symm.trans (hr.trans hout))
  have htime : 4*new.length+2+fuel=(3*new.length+(new.length+1+fuel))+1 := by omega
  change S.run (4*new.length+2+fuel) ⟨.read,[],.bit b,new⟩=_
  rw [htime,move_right S _ _ _ _ _ _ _ (by rfl)]
  exact hh

end popFirst
end QuartetApprox
