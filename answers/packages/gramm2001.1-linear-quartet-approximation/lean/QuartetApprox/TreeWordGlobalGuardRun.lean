module
public import QuartetApprox.TreeWordGlobalGuardCompare
@[expose] public section
namespace QuartetApprox.TreeWordGlobalGuard
open WordProgram TreeWordClasses
open TreeWordRelabel (unary)
set_option maxRecDepth 10000

/-- The actual early-rejection comparison program preserves every saved
word and accepts precisely when every requested adjacent inequality holds. -/
theorem guard_eval {K b : Nat} (l : Layout K b) (h : WellFormed l)
    (xs : List (Fin b×Fin b)) (distinct : ∀ pair∈xs,pair.1≠pair.2)
    (anchor : Fin b → Nat) (S : Nat) (r : RegisterFile K) (small : WordBound S r)
    (words : ∀ i,r (l.anchor i)=unary (anchor i)) :
    ∃ final : WordConfig K (GuardControl xs.length),
      (guardProgram l xs).eval (budget xs.length S) ⟨(guardProgram l xs).start,r⟩=some final ∧
      (guardAccepted xs.length final.state=true ↔ ∀ pair∈xs,anchor pair.1<anchor pair.2) ∧
      WordBound S final.registers ∧ StreamFrame (writes l) final.registers r := by
  induction xs generalizing r with
  | nil => exact ⟨⟨(),r⟩,rfl,by simp [guardAccepted],small,fun _ _ => rfl⟩
  | cons pair xs ih =>
    let slot := compareSlots l pair
    let a := anchor pair.1
    let c := anchor pair.2
    let compared := UnaryCompare.compareRegisters slot a c r
    let terminal : CompareControl := .second (.second (UnaryCompare.result a c))
    let cost := (r (slot 2)).length+(r (slot 3)).length+(r (slot 4)).length+7*a+7*c+2*min a c+25
    have hi := compareSlots_injective l h pair (distinct pair List.mem_cons_self)
    have ha : r (slot 0)=List.replicate a true := by simpa only [slot,compareSlots,Matrix.cons_val_zero,unary] using words pair.1
    have hc : r (slot 1)=List.replicate c true := by simpa only [slot,compareSlots,Matrix.cons_val_one,Matrix.cons_val_zero,unary] using words pair.2
    have costBound : cost≤25*(S+1) := compareClock_linear slot a c S r small ha hc
    have aS : a≤S := by have hh := small (slot 0); simpa only [ha,List.length_replicate] using hh
    have cS : c≤S := by have hh := small (slot 1); simpa only [hc,List.length_replicate] using hh
    have compSmall : WordBound S compared := compareRegisters_size slot a c S r small aS cS
    have compFrame : StreamFrame (writes l) compared r := compared_frame l pair a c r
    have compWords : ∀ i,compared (l.anchor i)=unary (anchor i) :=
      fun i => (compFrame _ (anchor_outside l h i)).trans (words i)
    by_cases less : a<c
    · obtain ⟨last,lastEval,lastCorrect,lastSmall,lastFrame⟩ :=
        ih (fun p hp => distinct p (List.mem_cons_of_mem pair hp)) compared compSmall compWords
      have flag : compareTerminal slot terminal=some .lt := (compareTerminal_lt slot a c).2 less
      have he := compareGuard_yes slot hi .lt (guardProgram l xs) (haltProgram K) a c r ha hc flag
        (budget xs.length S) last lastEval
      let out : WordConfig K (GuardControl (pair::xs).length) := (last.mapState Sum.inl).mapState (BranchState.second terminal)
      have hall : (guardProgram l (pair::xs)).eval (budget (pair::xs).length S)
          ⟨(guardProgram l (pair::xs)).start,r⟩=some out :=
        eval_larger _ _ _ _ _ he (by unfold budget; simp only [List.length_cons,Nat.add_mul,Nat.one_mul]; omega)
      refine ⟨out,hall,?_,lastSmall,?_⟩
      · change guardAccepted xs.length last.state=true ↔ ∀ p∈pair::xs,anchor p.1<anchor p.2
        simpa only [List.forall_mem_cons,show anchor pair.1<anchor pair.2 from less,true_and] using lastCorrect
      · intro j hj
        exact (lastFrame j hj).trans (compFrame j hj)
    · have flag : compareTerminal slot terminal≠some .lt := fun he => less ((compareTerminal_lt slot a c).1 he)
      have he := compareGuard_no slot hi .lt (guardProgram l xs) (haltProgram K) a c r ha hc flag
        1 ⟨(),compared⟩ rfl
      let out : WordConfig K (GuardControl (pair::xs).length) := ((⟨(),compared⟩ : WordConfig K Unit).mapState Sum.inr).mapState (BranchState.second terminal)
      have hall : (guardProgram l (pair::xs)).eval (budget (pair::xs).length S)
          ⟨(guardProgram l (pair::xs)).start,r⟩=some out :=
        eval_larger _ _ _ _ _ he (by unfold budget; simp only [List.length_cons,Nat.add_mul,Nat.one_mul]; omega)
      refine ⟨out,hall,?_,compSmall,compFrame⟩
      change false=true ↔ ∀ p∈pair::xs,anchor p.1<anchor p.2
      simp only [Bool.false_eq_true,List.forall_mem_cons,show ¬anchor pair.1<anchor pair.2 from less,false_and]

end QuartetApprox.TreeWordGlobalGuard
