module
public import QuartetApprox.MachineWordChoose
public import QuartetApprox.MachineWordCompare
@[expose] public section
namespace QuartetApprox.WordProgram
variable {K : Nat} {Q R : Type}

abbrev Control {K : Nat} {Q : Type} (_ : WordProgram K Q) := Q

def compareTerminal (slot : Fin 5 → Fin (K+1))
    (q : Control (UnaryCompare.preserveProgram slot)) : Option Ordering :=
  match q with
  | .second (.second .less) => some .lt
  | .second (.second .equal) => some .eq
  | .second (.second .greater) => some .gt
  | _ => none

def compareGuard (slot : Fin 5 → Fin (K+1)) (outcome : Ordering)
    (yes : WordProgram K Q) (no : WordProgram K R) :=
  branch (UnaryCompare.preserveProgram slot)
    (fun q => chooseProgram yes no (compareTerminal slot q == some outcome))

@[simp] theorem compareTerminal_lt (slot : Fin 5 → Fin (K+1)) (a b : Nat) :
    compareTerminal slot (.second (.second (UnaryCompare.result a b)))=some .lt ↔ a<b := by
  unfold UnaryCompare.result
  split_ifs <;> simp [compareTerminal] <;> omega

@[simp] theorem compareTerminal_eq (slot : Fin 5 → Fin (K+1)) (a b : Nat) :
    compareTerminal slot (.second (.second (UnaryCompare.result a b)))=some .eq ↔ a=b := by
  unfold UnaryCompare.result
  split_ifs <;> simp [compareTerminal] <;> omega

@[simp] theorem compareTerminal_gt (slot : Fin 5 → Fin (K+1)) (a b : Nat) :
    compareTerminal slot (.second (.second (UnaryCompare.result a b)))=some .gt ↔ b<a := by
  unfold UnaryCompare.result
  split_ifs <;> simp [compareTerminal] <;> omega

theorem compareClock_linear (slot : Fin 5 → Fin (K+1)) (a b S : Nat) (r : RegisterFile K)
    (hsize : ∀ i,(r i).length ≤ S)
    (ha : r (slot 0)=List.replicate a true) (hb : r (slot 1)=List.replicate b true) :
    (r (slot 2)).length+(r (slot 3)).length+(r (slot 4)).length+7*a+7*b+2*min a b+25 ≤ 25*(S+1) := by
  have h0 := hsize (slot 0)
  have h1 := hsize (slot 1)
  have h2 := hsize (slot 2)
  have h3 := hsize (slot 3)
  have h4 := hsize (slot 4)
  simp only [ha,hb,List.length_replicate] at h0 h1
  omega

theorem compareRegisters_size (slot : Fin 5 → Fin (K+1)) (a b S : Nat) (r : RegisterFile K)
    (hsize : ∀ i,(r i).length ≤ S) (ha : a ≤ S) (hb : b ≤ S) :
    ∀ i,(UnaryCompare.compareRegisters slot a b r i).length ≤ S := by
  intro i
  by_cases h3 : i=slot 3
  · subst i
    simp only [UnaryCompare.compareRegisters,Function.update_self,List.length_replicate]
    omega
  · by_cases h2 : i=slot 2
    · subst i
      simp only [UnaryCompare.compareRegisters,Function.update_of_ne h3,Function.update_self,List.length_replicate]
      omega
    · by_cases h4 : i=slot 4
      · subst i
        simp only [UnaryCompare.compareRegisters,Function.update_of_ne h3,Function.update_of_ne h2,
          Function.update_self,List.length_nil]
        omega
      · simpa only [UnaryCompare.compareRegisters,Function.update_of_ne h3,Function.update_of_ne h2,
          Function.update_of_ne h4] using hsize i

theorem compareGuard_yes (slot : Fin 5 → Fin (K+1)) (hi : Function.Injective slot)
    (outcome : Ordering) (yes : WordProgram K Q) (no : WordProgram K R)
    (a b : Nat) (r : RegisterFile K)
    (ha : r (slot 0)=List.replicate a true) (hb : r (slot 1)=List.replicate b true)
    (hflag : compareTerminal slot (.second (.second (UnaryCompare.result a b)))=some outcome)
    (fuel : Nat) (final : WordConfig K Q)
    (he : yes.eval fuel ⟨yes.start,UnaryCompare.compareRegisters slot a b r⟩=some final) :
    (compareGuard slot outcome yes no).eval
        (((r (slot 2)).length+(r (slot 3)).length+(r (slot 4)).length+7*a+7*b+2*min a b+25)+fuel+1)
        ⟨(compareGuard slot outcome yes no).start,r⟩=
      some ((final.mapState Sum.inl).mapState
        (BranchState.second (.second (.second (UnaryCompare.result a b))))) := by
  have hc := UnaryCompare.preserveProgram_eval slot hi a b r ha hb
  let terminal : Control (UnaryCompare.preserveProgram slot) := .second (.second (UnaryCompare.result a b))
  let which := compareTerminal slot terminal == some outcome
  have hw : which=true := by simp only [which,terminal,hflag,beq_self_eq_true]
  have hbranch : (chooseProgram yes no which).eval fuel
      ⟨(chooseProgram yes no which).start,UnaryCompare.compareRegisters slot a b r⟩=
      some (final.mapState Sum.inl) := by
    have hp := chooseProgram_eval_left yes no which fuel
      ⟨yes.start,UnaryCompare.compareRegisters slot a b r⟩
    rw [he,Option.map_some] at hp
    simpa only [chooseProgram,hw,ite_true,WordConfig.mapState] using hp
  have hall := branch_eval (UnaryCompare.preserveProgram slot)
    (fun q => chooseProgram yes no (compareTerminal slot q == some outcome)) _ _ _ fuel _ hc hbranch
  exact hall

theorem compareGuard_no (slot : Fin 5 → Fin (K+1)) (hi : Function.Injective slot)
    (outcome : Ordering) (yes : WordProgram K Q) (no : WordProgram K R)
    (a b : Nat) (r : RegisterFile K)
    (ha : r (slot 0)=List.replicate a true) (hb : r (slot 1)=List.replicate b true)
    (hflag : compareTerminal slot (.second (.second (UnaryCompare.result a b)))≠some outcome)
    (fuel : Nat) (final : WordConfig K R)
    (he : no.eval fuel ⟨no.start,UnaryCompare.compareRegisters slot a b r⟩=some final) :
    (compareGuard slot outcome yes no).eval
        (((r (slot 2)).length+(r (slot 3)).length+(r (slot 4)).length+7*a+7*b+2*min a b+25)+fuel+1)
        ⟨(compareGuard slot outcome yes no).start,r⟩=
      some ((final.mapState Sum.inr).mapState
        (BranchState.second (.second (.second (UnaryCompare.result a b))))) := by
  have hc := UnaryCompare.preserveProgram_eval slot hi a b r ha hb
  let terminal : Control (UnaryCompare.preserveProgram slot) := .second (.second (UnaryCompare.result a b))
  let which := compareTerminal slot terminal == some outcome
  have hw : which=false := by simpa only [which,terminal,beq_eq_false_iff_ne] using hflag
  have hbranch : (chooseProgram yes no which).eval fuel
      ⟨(chooseProgram yes no which).start,UnaryCompare.compareRegisters slot a b r⟩=
      some (final.mapState Sum.inr) := by
    have hp := chooseProgram_eval_right yes no which fuel
      ⟨no.start,UnaryCompare.compareRegisters slot a b r⟩
    rw [he,Option.map_some] at hp
    simpa only [chooseProgram,hw,Bool.false_eq_true,ite_false,WordConfig.mapState] using hp
  have hall := branch_eval (UnaryCompare.preserveProgram slot)
    (fun q => chooseProgram yes no (compareTerminal slot q == some outcome)) _ _ _ fuel _ hc hbranch
  exact hall

end QuartetApprox.WordProgram
