module
public import QuartetApprox.MachineReturn
@[expose] public section
namespace QuartetApprox

deriving instance Fintype for Symbol

/-- Symbols written by a one-cell right shift, excluding the final carry. -/
def shiftWrites (carry : Symbol) : List Symbol → List Symbol
  | [] => []
  | s::ss => carry::shiftWrites s ss

def shiftCarry (carry : Symbol) : List Symbol → Symbol
  | [] => carry
  | s::ss => shiftCarry s ss

@[simp] theorem shiftWrites_length (carry : Symbol) (xs : List Symbol) :
    (shiftWrites carry xs).length=xs.length := by
  induction xs generalizing carry with
  | nil => rfl
  | cons s ss ih => simp only [shiftWrites,List.length_cons,ih]

@[simp] theorem shiftWrites_append (carry : Symbol) (a b : List Symbol) :
    shiftWrites carry (a++b)=shiftWrites carry a++shiftWrites (shiftCarry carry a) b := by
  induction a generalizing carry with
  | nil => rfl
  | cons s ss ih => simp only [List.cons_append,shiftWrites,shiftCarry,ih]

@[simp] theorem shiftCarry_append (carry : Symbol) (a b : List Symbol) :
    shiftCarry carry (a++b)=shiftCarry (shiftCarry carry a) b := by
  induction a generalizing carry with
  | nil => rfl
  | cons s ss ih => simp only [List.cons_append,shiftCarry,ih]

theorem shiftWrites_complete (carry : Symbol) (xs : List Symbol) :
    shiftWrites carry xs++[shiftCarry carry xs]=carry::xs := by
  induction xs generalizing carry with
  | nil => rfl
  | cons s ss ih => simp only [shiftWrites,shiftCarry,List.cons_append,ih]

inductive ShiftState (K : Nat) (Q : Type) where
  | shift (remaining : Fin (K+1)) (carry : Symbol)
  | original (q : Q)
  deriving DecidableEq,Fintype

/-- Shift a nonempty register suffix one cell right. A finite separator
counter recognizes the end, preserving internal empty registers. -/
def shiftRegisters {Q : Type} (K : Nat) (entry : Fin (K+1)) (initial : Symbol)
    (P : FiniteControl Q) : FiniteControl (ShiftState K Q) where
  start := .shift entry initial
  transition q s := match q with
    | .original q => (P.transition q s).map (fun (q,w,d) => (.original q,w,d))
    | .shift remaining carry =>
      if remaining.val=0 then none
      else match s with
        | .bit b => some (.shift remaining (.bit b),carry,true)
        | .blank =>
          if remaining.val=1 then some (.original P.start,carry,true)
          else some (.shift ⟨remaining.val-1,by omega⟩ .blank,carry,true)

namespace shiftRegisters
open FiniteControl
variable {Q : Type} (K : Nat) (entry : Fin (K+1)) (initial : Symbol) (P : FiniteControl Q)

theorem original_run (fuel : Nat) (q : Q) (left : List Symbol) (here : Symbol) (right : List Symbol) :
    (shiftRegisters K entry initial P).run fuel ⟨.original q,left,here,right⟩=
      P.run fuel ⟨q,left,here,right⟩ := by
  induction fuel generalizing q left here right with
  | zero => rfl
  | succ fuel ih =>
    simp only [FiniteControl.run,shiftRegisters]
    cases ht : P.transition q here with
    | none => rfl
    | some step =>
      rcases step with ⟨next,written,dir⟩
      cases dir with
      | false => simpa only [shiftRegisters,Option.map_some] using ih next left.tail (left.headD .blank) (written::right)
      | true => simpa only [shiftRegisters,Option.map_some] using ih next (written::left) (right.headD .blank) right.tail

/-- Shifting the bits of one word carries only one finite-alphabet symbol. -/
theorem bits (word : List Bool) (r : Fin (K+1)) (hr : r.val≠0) (carry : Symbol)
    (fuel : Nat) (left suffix : List Symbol) :
    (shiftRegisters K entry initial P).run (word.length+fuel)
      ⟨.shift r carry,left,(word.map Symbol.bit++suffix).headD .blank,
        (word.map Symbol.bit++suffix).tail⟩ =
    (shiftRegisters K entry initial P).run fuel
      ⟨.shift r (shiftCarry carry (word.map Symbol.bit)),
        (shiftWrites carry (word.map Symbol.bit)).reverse++left,suffix.headD .blank,suffix.tail⟩ := by
  induction word generalizing carry left with
  | nil => simp only [List.length_nil,List.map_nil,List.nil_append,Nat.zero_add,
      shiftCarry,shiftWrites,List.reverse_nil]
  | cons b bs ih =>
    have ht : (shiftRegisters K entry initial P).transition (.shift r carry) (.bit b)=
        some (.shift r (.bit b),carry,true) := by simp only [shiftRegisters,hr,ite_false]
    rw [List.length_cons,Nat.succ_add]
    simp only [List.map_cons,List.cons_append,List.headD_cons,List.tail_cons]
    rw [move_right (shiftRegisters K entry initial P) _ _ _ _ _ _ _ ht,ih]
    simp only [List.map_cons,shiftWrites,shiftCarry,List.reverse_cons,List.append_assoc,List.singleton_append]

/-- Right shifting an entire register suffix takes exactly its encoded
length. The final blank separator is the pending carry at the new head. -/
theorem complete (words : List (List Bool)) (nonempty : words≠[]) (bound : words.length ≤ K)
    (carry : Symbol) (fuel : Nat) (left : List Symbol) :
    (shiftRegisters K entry initial P).run ((registerTape words).length+fuel)
      ⟨.shift ⟨words.length,by omega⟩ carry,left,(registerTape words).headD .blank,
        (registerTape words).tail⟩ =
    P.run fuel ⟨P.start,(shiftWrites carry (registerTape words)).reverse++left,.blank,[]⟩ := by
  induction words generalizing carry left with
  | nil => exact False.elim (nonempty rfl)
  | cons word words ih =>
    let r : Fin (K+1) := ⟨(word::words).length,by omega⟩
    have hr : r.val≠0 := by simp [r]
    have htime : (registerTape (word::words)).length+fuel=
        word.length+((registerTape words).length+fuel+1) := by
      simp only [registerTape,List.length_append,List.length_map,List.length_cons]; omega
    rw [htime]
    change (shiftRegisters K entry initial P).run (word.length+((registerTape words).length+fuel+1))
      ⟨.shift r carry,left,(word.map Symbol.bit++.blank::registerTape words).headD .blank,
        (word.map Symbol.bit++.blank::registerTape words).tail⟩=_
    have hb := bits K entry initial P word r hr carry ((registerTape words).length+fuel+1)
      left (.blank::registerTape words)
    rw [hb]
    simp only [List.headD_cons,List.tail_cons]
    cases words with
    | nil =>
      have ht : (shiftRegisters K entry initial P).transition
          (.shift r (shiftCarry carry (word.map Symbol.bit))) .blank=
          some (.original P.start,shiftCarry carry (word.map Symbol.bit),true) := by
        simp [shiftRegisters,r]
      simp only [registerTape,List.length_nil,Nat.zero_add]
      rw [move_right (shiftRegisters K entry initial P) fuel _ _ _ _ _ _ ht,original_run]
      simp only [registerTape,shiftWrites_append,shiftWrites,shiftCarry,List.reverse_append,
        List.reverse_cons,List.reverse_nil,List.singleton_append,List.cons_append,List.nil_append,
        List.append_assoc,List.headD_nil,List.tail_nil]
    | cons next rest =>
      have hbound : (next::rest).length ≤ K := by simp only [List.length_cons] at bound ⊢; omega
      let r' : Fin (K+1) := ⟨(next::rest).length,by omega⟩
      have ht : (shiftRegisters K entry initial P).transition
          (.shift r (shiftCarry carry (word.map Symbol.bit))) .blank=
          some (.shift r' .blank,shiftCarry carry (word.map Symbol.bit),true) := by
        simp [shiftRegisters,r,r']
      rw [move_right (shiftRegisters K entry initial P) ((registerTape (next::rest)).length+fuel) _ _ _ _ _ _ ht]
      rw [ih (by simp) hbound]
      simp only [registerTape,shiftWrites_append,shiftWrites,shiftCarry,List.reverse_append,
        List.reverse_cons,List.append_assoc,List.singleton_append,List.cons_append,List.nil_append]

end shiftRegisters

theorem shiftCarry_registerTape (carry : Symbol) (words : List (List Bool)) (hne : words≠[]) :
    shiftCarry carry (registerTape words)=.blank := by
  induction words generalizing carry with
  | nil => exact False.elim (hne rfl)
  | cons word words ih =>
    rw [registerTape,shiftCarry_append]
    change shiftCarry .blank (registerTape words)=.blank
    cases words with
    | nil => rfl
    | cons next rest => exact ih .blank (by simp)

/-- The symbol-shift representation equals the encoded register push. -/
theorem pushed_register_reverse (b : Bool) (word : List Bool) (words : List (List Bool)) :
    (registerTape ((b::word)::words)).reverse=
      .blank::(shiftWrites (.bit b) (registerTape (word::words))).reverse := by
  have h := shiftWrites_complete (.bit b) (registerTape (word::words))
  rw [shiftCarry_registerTape (.bit b) (word::words) (by simp)] at h
  have he : registerTape ((b::word)::words)=.bit b::registerTape (word::words) := rfl
  rw [he,← h]
  simp only [List.reverse_append,List.reverse_cons,List.reverse_nil,List.singleton_append,List.nil_append,List.cons_append]

/-- Push at register zero by a real suffix shift followed by counted return. -/
def pushFirst {Q : Type} (K : Nat) (entry : Fin (K+1)) (b : Bool) (P : FiniteControl Q) :
    FiniteControl (ShiftState K (ReturnState K Q)) :=
  shiftRegisters K entry (.bit b) (returnRegisters K entry P)

namespace pushFirst
open FiniteControl
variable {Q : Type} (K : Nat) (entry : Fin (K+1)) (b : Bool) (P : FiniteControl Q)

/-- A whole register push returns to register zero, preserving every other
register. Its exact cost is twice the old encoded file length plus two. -/
theorem complete (word : List Bool) (words : List (List Bool))
    (he : entry.val=(word::words).length) (fuel : Nat) :
    (pushFirst K entry b P).run (2*(registerTape (word::words)).length+2+fuel)
      ⟨(pushFirst K entry b P).start,[],(registerTape (word::words)).headD .blank,
        (registerTape (word::words)).tail⟩ =
    P.run fuel ⟨P.start,[],(registerTape ((b::word)::words)).headD .blank,
      (registerTape ((b::word)::words)).tail⟩ := by
  have bound : (word::words).length ≤ K := by have hh := entry.isLt; omega
  have heq : entry=⟨(word::words).length,by omega⟩ := Fin.ext he
  let old := registerTape (word::words)
  let new := registerTape ((b::word)::words)
  let R := returnRegisters K entry P
  have hlen : new.length=old.length+1 := by
    dsimp [new,old]
    simp only [registerTape,List.map_cons,List.cons_append,List.length_cons]
  have hs := shiftRegisters.complete K entry (.bit b) R (word::words) (by simp) bound (.bit b)
    (new.length+1+fuel) []
  have hr := returnRegisters.complete K entry P ((b::word)::words) (by simpa using bound) fuel [] []
  have hrev : new.reverse=.blank::(shiftWrites (.bit b) old).reverse :=
    pushed_register_reverse b word words
  simp only [List.append_nil,List.nil_append] at hs hr
  rw [hrev] at hr
  simp only [List.cons_append,List.headD_cons,List.tail_cons] at hr
  have hpad := left_blank_padding R (new.length+1+fuel)
    (.scan ⟨(word::words).length,by omega⟩) (shiftWrites (.bit b) old).reverse .blank [] 1
  simp only [List.replicate_succ,List.replicate_zero] at hpad
  have hout := left_blank_padding P fuel P.start [] (new.headD .blank) new.tail 1
  simp only [List.nil_append,List.replicate_succ,List.replicate_zero] at hout
  change (pushFirst K entry b P).run (2*old.length+2+fuel) _=_
  rw [show 2*old.length+2+fuel=old.length+(new.length+1+fuel) by omega]
  have hstart : R.start=.scan ⟨(word::words).length,by omega⟩ := by
    change ReturnState.scan entry=ReturnState.scan _
    exact congrArg ReturnState.scan heq
  rw [hstart] at hs
  have hh := hs.trans (hpad.symm.trans (hr.trans hout))
  simpa only [pushFirst,shiftRegisters,R,heq] using hh

end pushFirst
end QuartetApprox
