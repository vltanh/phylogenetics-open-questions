module
public import QuartetApprox.MachineTape
@[expose] public section
namespace QuartetApprox

/-- Registers contain bit words and are separated by actual blank symbols.
The number of registers is a program constant, not an input-dependent state. -/
def registerTape : List (List Bool) → List Symbol
  | [] => []
  | word::words => word.map Symbol.bit++Symbol.blank::registerTape words

@[simp] theorem registerTape_append (a b : List (List Bool)) :
    registerTape (a++b)=registerTape a++registerTape b := by
  induction a with
  | nil => rfl
  | cons w ws ih => simp only [List.cons_append,registerTape,ih,List.append_assoc,List.cons_append]

@[simp] theorem registerTape_length (words : List (List Bool)) :
    (registerTape words).length=(words.map List.length).sum+words.length := by
  induction words with
  | nil => rfl
  | cons w ws ih => simp only [registerTape,List.length_append,List.length_map,
      List.length_cons,List.map_cons,List.sum_cons,ih]; omega

inductive SeekState (K : Nat) (Q : Type) where
  | scan (remaining : Fin (K+1))
  | original (q : Q)
  deriving DecidableEq,Fintype

/-- Seek a fixed register by counting its preceding blank separators in
finite control. Once found, run the supplied continuation on that tape. -/
def seekRegister {Q : Type} (K : Nat) (entry : Fin (K+1)) (P : FiniteControl Q) :
    FiniteControl (SeekState K Q) where
  start := .scan entry
  transition q s := match q with
    | .scan remaining =>
      if h : remaining.val=0 then
        (P.transition P.start s).map (fun (q,w,d) => (.original q,w,d))
      else match s with
        | .bit b => some (.scan remaining,.bit b,true)
        | .blank => some (.scan ⟨remaining.val-1,by omega⟩,.blank,true)
    | .original q => (P.transition q s).map (fun (q,w,d) => (.original q,w,d))

namespace seekRegister
open FiniteControl
variable {Q : Type} (K : Nat) (entry : Fin (K+1)) (P : FiniteControl Q)

theorem original_run (fuel : Nat) (q : Q) (left : List Symbol) (here : Symbol) (right : List Symbol) :
    (seekRegister K entry P).run fuel ⟨.original q,left,here,right⟩=
      P.run fuel ⟨q,left,here,right⟩ := by
  induction fuel generalizing q left here right with
  | zero => rfl
  | succ fuel ih =>
    simp only [FiniteControl.run,seekRegister]
    cases ht : P.transition q here with
    | none => rfl
    | some step =>
      rcases step with ⟨next,written,dir⟩
      cases dir with
      | false => simpa only [seekRegister,Option.map_some] using ih next left.tail (left.headD .blank) (written::right)
      | true => simpa only [seekRegister,Option.map_some] using ih next (written::left) (right.headD .blank) right.tail

theorem zero (fuel : Nat) (left : List Symbol) (here : Symbol) (right : List Symbol) :
    (seekRegister K entry P).run fuel ⟨.scan 0,left,here,right⟩=
      P.run fuel ⟨P.start,left,here,right⟩ := by
  cases fuel with
  | zero => rfl
  | succ fuel =>
    have ht : (seekRegister K entry P).transition (.scan 0) here=
        (P.transition P.start here).map (fun (q,w,d) => (SeekState.original q,w,d)) := rfl
    rw [FiniteControl.run,ht,FiniteControl.run]
    cases h : P.transition P.start here with
    | none => rfl
    | some step =>
      rcases step with ⟨next,written,dir⟩
      cases dir with
      | false => simpa only [Option.map_some] using original_run K entry P fuel next left.tail (left.headD .blank) (written::right)
      | true => simpa only [Option.map_some] using original_run K entry P fuel next (written::left) (right.headD .blank) right.tail

/-- Seeking a register costs exactly the number of tape symbols preceding
it, including all empty-register separators. -/
theorem complete (before : List (List Bool)) (bound : before.length ≤ K)
    (fuel : Nat) (left suffix : List Symbol) :
    (seekRegister K entry P).run ((registerTape before).length+fuel)
      ⟨.scan ⟨before.length,by omega⟩,left,(registerTape before++suffix).headD .blank,
        (registerTape before++suffix).tail⟩ =
    P.run fuel ⟨P.start,(registerTape before).reverse++left,suffix.headD .blank,suffix.tail⟩ := by
  induction before generalizing left with
  | nil => simpa only [registerTape,List.length_nil,List.nil_append,List.reverse_nil,Nat.zero_add,Fin.mk_zero]
      using zero K entry P fuel left (suffix.headD .blank) suffix.tail
  | cons word words ih =>
    have hb : words.length ≤ K := by simp only [List.length_cons] at bound; omega
    let r : Fin (K+1) := ⟨(word::words).length,by omega⟩
    have hr : r.val≠0 := by simp [r]
    have hr' : r≠0 := by intro h; apply hr; exact congrArg Fin.val h
    have hs : ∀ s∈word.map Symbol.bit,
        (seekRegister K entry P).transition (.scan r) s=some (.scan r,s,true) := by
      intro s hs
      obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hs
      simp [seekRegister,hr,hr']
    have hw := walk_right (seekRegister K entry P) (.scan r) (word.map Symbol.bit) hs
      ((registerTape words).length+fuel+1) left (.blank::(registerTape words++suffix))
    simp only [List.length_map] at hw
    have htime : (registerTape (word::words)).length+fuel=
        word.length+((registerTape words).length+fuel+1) := by
      simp only [registerTape,List.length_append,List.length_map,List.length_cons]; omega
    rw [htime]
    simp only [registerTape,List.append_assoc,List.cons_append]
    change (seekRegister K entry P).run (word.length+((registerTape words).length+fuel+1))
      ⟨.scan r,left,(word.map Symbol.bit++(.blank::(registerTape words++suffix))).headD .blank,
        (word.map Symbol.bit++(.blank::(registerTape words++suffix))).tail⟩=_
    rw [hw]
    simp only [List.headD_cons,List.tail_cons]
    have ht : (seekRegister K entry P).transition (.scan r) .blank=
        some (.scan ⟨words.length,by omega⟩,.blank,true) := by
      simp [seekRegister,hr,r]
    rw [move_right (seekRegister K entry P) ((registerTape words).length+fuel) _ _ _ _ _ _ ht]
    rw [ih hb]
    simp only [registerTape,List.reverse_append,List.reverse_cons,List.reverse_nil,
      List.singleton_append,List.append_assoc,List.cons_append,List.nil_append]

end seekRegister
end QuartetApprox
