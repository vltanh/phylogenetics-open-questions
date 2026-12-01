module
public import QuartetApprox.MachineRegisters
@[expose] public section
namespace QuartetApprox

inductive ReturnState (K : Nat) (Q : Type) where
  | scan (remaining : Fin (K+1))
  | original (q : Q)
  deriving DecidableEq,Fintype

/-- Return across a fixed number of word-register separators. A finite count
keeps empty registers distinct from the blank boundary before register zero. -/
def returnRegisters {Q : Type} (K : Nat) (entry : Fin (K+1)) (P : FiniteControl Q) :
    FiniteControl (ReturnState K Q) where
  start := .scan entry
  transition q s := match q,s with
    | .scan remaining,.bit b => some (.scan remaining,.bit b,false)
    | .scan remaining,.blank =>
      if h : remaining.val=0 then some (.original P.start,.blank,true)
      else some (.scan ⟨remaining.val-1,by omega⟩,.blank,false)
    | .original q,s => (P.transition q s).map (fun (q,w,d) => (.original q,w,d))

namespace returnRegisters
open FiniteControl
variable {Q : Type} (K : Nat) (entry : Fin (K+1)) (P : FiniteControl Q)

theorem original_run (fuel : Nat) (q : Q) (left : List Symbol) (here : Symbol) (right : List Symbol) :
    (returnRegisters K entry P).run fuel ⟨.original q,left,here,right⟩=
      P.run fuel ⟨q,left,here,right⟩ := by
  induction fuel generalizing q left here right with
  | zero => rfl
  | succ fuel ih =>
    simp only [FiniteControl.run,returnRegisters]
    cases ht : P.transition q here with
    | none => rfl
    | some step =>
      rcases step with ⟨next,written,dir⟩
      cases dir with
      | false => simpa only [returnRegisters,Option.map_some] using ih next left.tail (left.headD .blank) (written::right)
      | true => simpa only [returnRegisters,Option.map_some] using ih next (written::left) (right.headD .blank) right.tail

/-- Reverse scanning restores every register, including each separator. -/
theorem skip (words : List (List Bool)) (bound : words.length ≤ K)
    (fuel : Nat) (left right : List Symbol) :
    (returnRegisters K entry P).run ((registerTape words).length+fuel)
      ⟨.scan ⟨words.length,by omega⟩,
        ((registerTape words).reverse++Symbol.blank::left).tail,
        ((registerTape words).reverse++Symbol.blank::left).headD .blank,right⟩ =
    (returnRegisters K entry P).run fuel
      ⟨.scan 0,left,.blank,registerTape words++right⟩ := by
  induction words using List.reverseRecOn generalizing right with
  | nil => simp only [registerTape,List.length_nil,List.reverse_nil,List.nil_append,
      List.headD_cons,List.tail_cons,Nat.zero_add,Fin.mk_zero]
  | append_singleton words word ih =>
    have hb : words.length ≤ K := by simp only [List.length_append,List.length_singleton] at bound; omega
    let r : Fin (K+1) := ⟨words.length,by omega⟩
    let r' : Fin (K+1) := ⟨(words++[word]).length,by omega⟩
    have hr : r'.val≠0 := by simp [r']
    have ht : (returnRegisters K entry P).transition (.scan r') .blank=
        some (.scan r,.blank,false) := by simp [returnRegisters,r',r]
    have htime : (registerTape (words++[word])).length+fuel=
        (word.length+((registerTape words).length+fuel))+1 := by
      simp only [registerTape_append,registerTape,List.length_append,List.length_map,
        List.length_cons,List.length_nil]; omega
    rw [htime]
    simp only [registerTape_append,registerTape,List.append_nil,List.reverse_append,
      List.reverse_cons,List.reverse_nil,List.singleton_append,List.append_assoc,
      List.cons_append,List.headD_cons,List.tail_cons]
    change (returnRegisters K entry P).run ((word.length+((registerTape words).length+fuel))+1)
      ⟨.scan r',(word.map Symbol.bit).reverse++((registerTape words).reverse++.blank::left),
        .blank,right⟩=_
    rw [move_left (returnRegisters K entry P) _ _ _ _ _ _ _ ht]
    have hs : ∀ s∈(word.map Symbol.bit).reverse,
        (returnRegisters K entry P).transition (.scan r) s=some (.scan r,s,false) := by
      intro s hs
      obtain ⟨b,hb,rfl⟩ := List.mem_map.mp (List.mem_reverse.mp hs)
      rfl
    have hw := walk_left (returnRegisters K entry P) (.scan r) ((word.map Symbol.bit).reverse) hs
      ((registerTape words).length+fuel) ((registerTape words).reverse++.blank::left) (.blank::right)
    simp only [List.length_reverse,List.length_map,List.reverse_reverse] at hw
    rw [hw,ih hb]
    rfl

/-- Returning reaches the continuation at register zero with exact linear
cost, without assuming any high-level machine simulation theorem. -/
theorem complete (words : List (List Bool)) (bound : words.length ≤ K)
    (fuel : Nat) (left right : List Symbol) :
    (returnRegisters K entry P).run ((registerTape words).length+1+fuel)
      ⟨.scan ⟨words.length,by omega⟩,
        ((registerTape words).reverse++Symbol.blank::left).tail,
        ((registerTape words).reverse++Symbol.blank::left).headD .blank,right⟩ =
    P.run fuel ⟨P.start,.blank::left,(registerTape words++right).headD .blank,
      (registerTape words++right).tail⟩ := by
  rw [show (registerTape words).length+1+fuel=(registerTape words).length+(fuel+1) by omega,
    skip K entry P words bound (fuel+1) left right]
  have ht : (returnRegisters K entry P).transition (.scan 0) .blank=
      some (.original P.start,.blank,true) := rfl
  rw [move_right (returnRegisters K entry P) fuel _ _ _ _ _ _ ht,original_run]

end returnRegisters
end QuartetApprox
