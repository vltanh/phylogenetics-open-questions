module
public import QuartetApprox.FiniteControl
public import QuartetApprox.MachineLemmas
@[expose] public section
namespace QuartetApprox.FiniteControl

variable {Q : Type} (P : FiniteControl Q)

/-- A transition-preserving state map transfers a macro execution to a
larger finite-control program with exactly the same tape and fuel. The map
need not be injective; the transition equation states every required fact. -/
theorem run_map {R : Type} (D : FiniteControl R) (f : Q → R)
    (hf : ∀ q s,D.transition (f q) s=
      (P.transition q s).map (fun (q,w,d) => (f q,w,d)))
    (fuel : Nat) (c : Cfg Q) :
    D.run fuel ⟨f c.state,c.left,c.here,c.right⟩=P.run fuel c := by
  induction fuel generalizing c with
  | zero => rfl
  | succ fuel ih =>
    rw [run,hf,run]
    cases ht : P.transition c.state c.here with
    | none => rfl
    | some step =>
      rcases step with ⟨next,written,dir⟩
      cases dir with
      | false => simpa only [Option.map_some] using ih ⟨next,c.left.tail,c.left.headD .blank,written::c.right⟩
      | true => simpa only [Option.map_some] using ih ⟨next,written::c.left,c.right.headD .blank,c.right.tail⟩

/-- Extra fuel does not change a halting named-control execution. -/
theorem run_add_fuel (fuel extra : Nat) (c : Cfg Q) (out : List Bool)
    (h : P.run fuel c=some out) : P.run (fuel+extra) c=some out := by
  induction fuel generalizing c with
  | zero => simp [run] at h
  | succ fuel ih =>
    rw [Nat.succ_add]
    cases hs : P.transition c.state c.here with
    | none => simpa only [run,hs] using h
    | some step =>
      rcases step with ⟨next,written,dir⟩
      cases dir <;> simp only [run,hs] at h ⊢ <;> exact ih _ h

theorem move_right (fuel : Nat) (q next : Q) (left : List Symbol) (here written : Symbol)
    (right : List Symbol) (h : P.transition q here=some (next,written,true)) :
    P.run (fuel+1) ⟨q,left,here,right⟩ =
      P.run fuel ⟨next,written::left,right.headD .blank,right.tail⟩ := by
  rw [run,h]

theorem move_left (fuel : Nat) (q next : Q) (left : List Symbol) (here written : Symbol)
    (right : List Symbol) (h : P.transition q here=some (next,written,false)) :
    P.run (fuel+1) ⟨q,left,here,right⟩ =
      P.run fuel ⟨next,left.tail,left.headD .blank,written::right⟩ := by
  rw [run,h]

/-- Scan an explicit finite segment to the right, preserving every symbol. -/
theorem walk_right (q : Q) (segment : List Symbol)
    (h : ∀ s∈segment,P.transition q s=some (q,s,true))
    (fuel : Nat) (left suffix : List Symbol) :
    P.run (segment.length+fuel)
      ⟨q,left,(segment++suffix).headD .blank,(segment++suffix).tail⟩ =
    P.run fuel ⟨q,segment.reverse++left,suffix.headD .blank,suffix.tail⟩ := by
  induction segment generalizing left with
  | nil => simp
  | cons s ss ih =>
    have hs := h s (by simp)
    have hss : ∀ t∈ss,P.transition q t=some (q,t,true) := fun t ht => h t (by simp [ht])
    rw [List.length_cons,Nat.succ_add]
    simp only [List.cons_append,List.headD_cons,List.tail_cons]
    rw [move_right P _ _ _ _ _ _ _ hs,ih hss]
    simp only [List.reverse_cons,List.append_assoc,List.singleton_append]

/-- Scan an explicit finite segment to the left, preserving every symbol. -/
theorem walk_left (q : Q) (segment : List Symbol)
    (h : ∀ s∈segment,P.transition q s=some (q,s,false))
    (fuel : Nat) (before right : List Symbol) :
    P.run (segment.length+fuel)
      ⟨q,(segment++before).tail,(segment++before).headD .blank,right⟩ =
    P.run fuel ⟨q,before.tail,before.headD .blank,segment.reverse++right⟩ := by
  induction segment generalizing right with
  | nil => simp
  | cons s ss ih =>
    have hs := h s (by simp)
    have hss : ∀ t∈ss,P.transition q t=some (q,t,false) := fun t ht => h t (by simp [ht])
    rw [List.length_cons,Nat.succ_add]
    simp only [List.cons_append,List.headD_cons,List.tail_cons]
    rw [move_left P _ _ _ _ _ _ _ hs,ih hss]
    simp only [List.reverse_cons,List.append_assoc,List.singleton_append]

/-- Finite explicit blank padding is indistinguishable from implicit blanks. -/
theorem left_blank_padding (fuel : Nat) (q : Q) (left : List Symbol)
    (here : Symbol) (right : List Symbol) (padding : Nat) :
    P.run fuel ⟨q,left++List.replicate padding .blank,here,right⟩ =
      P.run fuel ⟨q,left,here,right⟩ := by
  induction fuel generalizing q left here right padding with
  | zero => rfl
  | succ fuel ih =>
    cases ht : P.transition q here with
    | none => simp only [run,ht]
    | some step =>
      rcases step with ⟨next,written,dir⟩
      cases dir with
      | true =>
        simp only [run,ht]
        exact ih next (written::left) (right.headD .blank) right.tail padding
      | false =>
        simp only [run,ht]
        cases left with
        | cons a as =>
          simpa only [List.cons_append,List.tail_cons,List.headD_cons] using
            ih next as a (written::right) padding
        | nil =>
          cases padding with
          | zero => rfl
          | succ padding =>
            simpa only [List.nil_append,List.replicate_succ,List.tail_cons,
              List.headD_cons,List.tail_nil,List.headD_nil] using
              ih next [] .blank (written::right) padding

end QuartetApprox.FiniteControl

namespace QuartetApprox
@[simp] theorem bits_map_bit (xs : List Bool) : bits (xs.map Symbol.bit)=xs := by
  induction xs with
  | nil => rfl
  | cons b bs ih => simp only [List.map_cons,bits,ih]

theorem bits_blank_padding (xs : List Symbol) (padding : Nat) :
    bits (xs++List.replicate padding .blank)=bits xs := by
  induction xs with
  | nil => cases padding <;> rfl
  | cons s ss ih => cases s <;> simp only [List.cons_append,bits,ih]

namespace FiniteControl
variable {Q : Type} (P : FiniteControl Q)

theorem right_blank_padding (fuel : Nat) (q : Q) (left : List Symbol)
    (here : Symbol) (right : List Symbol) (padding : Nat) :
    P.run fuel ⟨q,left,here,right++List.replicate padding .blank⟩ =
      P.run fuel ⟨q,left,here,right⟩ := by
  induction fuel generalizing q left here right padding with
  | zero => rfl
  | succ fuel ih =>
    cases ht : P.transition q here with
    | none => simpa only [run,ht,← List.cons_append,bits_blank_padding]
    | some step =>
      rcases step with ⟨next,written,dir⟩
      cases dir with
      | false =>
        simp only [run,ht]
        exact ih next left.tail (left.headD .blank) (written::right) padding
      | true =>
        simp only [run,ht]
        cases right with
        | cons a as =>
          simpa only [List.cons_append,List.tail_cons,List.headD_cons] using
            ih next (written::left) a as padding
        | nil =>
          cases padding with
          | zero => rfl
          | succ padding =>
            simpa only [List.nil_append,List.replicate_succ,List.tail_cons,
              List.headD_cons,List.tail_nil,List.headD_nil] using
              ih next (written::left) .blank [] padding

/-- Explicit blank padding after a nonempty tape word changes neither its
initial head symbol nor any later computation. -/
theorem right_word_padding (fuel : Nat) (q : Q) (left word : List Symbol)
    (hne : word≠[]) (padding : Nat) :
    P.run fuel ⟨q,left,(word++List.replicate padding Symbol.blank).headD Symbol.blank,
      (word++List.replicate padding Symbol.blank).tail⟩=
    P.run fuel ⟨q,left,word.headD Symbol.blank,word.tail⟩ := by
  cases word with
  | nil => exact False.elim (hne rfl)
  | cons a as =>
    simpa only [List.cons_append,List.headD_cons,List.tail_cons] using
      right_blank_padding P fuel q left a as padding

end FiniteControl
end QuartetApprox
