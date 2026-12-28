module
public import QuartetApprox.MachineWordCallOutput
@[expose] public section
namespace QuartetApprox.MachineCall
open WordProgram

/-- The simulator follows the original machine for its actual halting run.
The clock counts concrete word instructions and includes output extraction
and complete cleanup, with no runtime oracle in the program. -/
theorem run_eval (M : Machine) (fuel : Nat) (c : Config M) (out : List Bool)
    (hr : run M fuel c=some out) :
    ∃ cost : Nat, cost ≤ 20*(c.left.length+c.right.length+2*fuel+3) ∧
      (program M).eval cost ⟨.step c.state c.here,registers c.left c.right⟩=
        some ⟨.halt,initialRegisters out⟩ := by
  induction fuel generalizing c with
  | zero => simp only [run,reduceCtorEq] at hr
  | succ fuel ih =>
    rcases c with ⟨q,left,here,right⟩
    cases ht : M.transition q here with
    | none =>
      simp only [run,ht,Option.some.injEq] at hr
      subst out
      obtain ⟨cost,hcost,he⟩ := halt_eval M q left right here ht
      exact ⟨cost,by dsimp only; omega,he⟩
    | some v =>
      rcases v with ⟨next,written,dir⟩
      obtain ⟨stepCost,hpos,hstepCost,hstep⟩ := transition_eval M q next here written dir left right ht
      cases dir with
      | false =>
        simp only [run,ht] at hr
        obtain ⟨cost,hcost,he⟩ := ih ⟨next,left.tail,left.headD .blank,written::right⟩ hr
        refine ⟨stepCost+cost,?_,?_⟩
        · have hl : left.tail.length ≤ left.length := by cases left <;> simp
          simp only [List.length_cons] at hcost
          dsimp only at hcost ⊢
          omega
        · simpa only [Bool.false_eq_true,ite_false] using (hstep cost).trans he
      | true =>
        simp only [run,ht] at hr
        obtain ⟨cost,hcost,he⟩ := ih ⟨next,written::left,right.headD .blank,right.tail⟩ hr
        refine ⟨stepCost+cost,?_,?_⟩
        · have hl : right.tail.length ≤ right.length := by cases right <;> simp
          simp only [List.length_cons] at hcost
          dsimp only at hcost ⊢
          omega
        · simpa only [ite_true] using (hstep cost).trans he

theorem run_eval_bounded (M : Machine) (fuel : Nat) (c : Config M) (out : List Bool)
    (hr : run M fuel c=some out) :
    (program M).eval (20*(c.left.length+c.right.length+2*fuel+3))
        ⟨.step c.state c.here,registers c.left c.right⟩=
      some ⟨.halt,initialRegisters out⟩ := by
  obtain ⟨cost,hcost,he⟩ := run_eval M fuel c out hr
  have hp := (program M).eval_add_fuel cost
    (20*(c.left.length+c.right.length+2*fuel+3)-cost) _ _ he
  simpa only [Nat.add_sub_of_le hcost] using hp

end QuartetApprox.MachineCall
