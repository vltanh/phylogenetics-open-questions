module
public import QuartetApprox.MachineWordCall
public import QuartetApprox.MachineWordRepeat
public import QuartetApprox.MachineWordBranch
public import QuartetApprox.MachineWordUnary
public import QuartetApprox.MachineWordWrite
@[expose] public section
namespace QuartetApprox

/-- The original machine cannot produce more stored output symbols than
its initial finite tape and one additional cell per transition. -/
theorem run_output_length (M : Machine) (fuel : Nat) (c : Config M) (out : List Bool)
    (hr : run M fuel c=some out) :
    out.length ≤ c.left.length+c.right.length+fuel+1 := by
  induction fuel generalizing c with
  | zero => simp only [run,reduceCtorEq] at hr
  | succ fuel ih =>
    rcases c with ⟨q,left,here,right⟩
    cases ht : M.transition q here with
    | none =>
      simp only [run,ht,Option.some.injEq] at hr
      subst out
      have hb := MachineCall.bits_length (here::right)
      simp only [List.length_cons] at hb
      dsimp only
      omega
    | some value =>
      rcases value with ⟨next,written,dir⟩
      cases dir with
      | false =>
        simp only [run,ht] at hr
        have hb := ih ⟨next,left.tail,left.headD .blank,written::right⟩ hr
        have htail : left.tail.length ≤ left.length := by cases left <;> simp
        simp only [List.length_cons] at hb
        dsimp only at hb ⊢
        omega
      | true =>
        simp only [run,ht] at hr
        have hb := ih ⟨next,written::left,right.headD .blank,right.tail⟩ hr
        have htail : right.tail.length ≤ right.length := by cases right <;> simp
        simp only [List.length_cons] at hb
        dsimp only at hb ⊢
        omega

theorem executes_output_length (M : Machine) (input out : List Bool) (fuel : Nat)
    (hr : executes M input out fuel) : out.length ≤ input.length+fuel+1 := by
  have hb := run_output_length M fuel
    ⟨0,[],(input.map Symbol.bit).headD .blank,(input.map Symbol.bit).tail⟩ out hr
  have htail : (input.map Symbol.bit).tail.length ≤ input.length := by cases input <;> simp
  simp only [List.length_nil,Nat.zero_add] at hb
  omega

namespace WordProgram

theorem loopClock_polynomial (n N C d : Nat) (hn : n ≤ N+1) :
    n*(C*(N+1)^d+2)+2 ≤ (C+4)*(N+1)^(d+1) := by
  let x := N+1
  let p := x^d
  let y := p*x
  have hx : 1 ≤ x := by dsimp [x]; omega
  have hp : 1 ≤ p := Nat.one_le_pow d x (by omega)
  have hxy : x ≤ y := by simpa only [Nat.one_mul] using Nat.mul_le_mul_right x hp
  have hsmall : 2*n+2 ≤ 4*y := by
    calc
      _ ≤ 4*x := by dsimp [x]; omega
      _ ≤ _ := Nat.mul_le_mul_left 4 hxy
  have hprod := Nat.mul_le_mul_right (C*p) hn
  change n*(C*p+2)+2 ≤ (C+4)*x^(d+1)
  calc
    _ = n*(C*p)+(2*n+2) := by ring
    _ ≤ x*(C*p)+4*y := Nat.add_le_add hprod hsmall
    _ = (C+4)*y := by dsimp [y]; ring
    _ = _ := by rw [show y=x^(d+1) by dsimp [y,p]; rw [pow_succ]]

end WordProgram

namespace MachineCall
open WordProgram

def composeProgram (M N : Machine) := WordProgram.sequence (program M) (program N)

/-- Sequential calls execute the supplied machines' actual transition
tables and pass their literal bit output as the next literal bit input. -/
theorem eval_compose (M N : Machine) (input middle out : List Bool) (first second : Nat)
    (hfirst : executes M input middle first) (hsecond : executes N middle out second) :
    (composeProgram M N).eval
        (200*(input.length+first+1)+200*(middle.length+second+1)+1)
        ((composeProgram M N).initialConfig input)=
      some ⟨.second .halt,initialRegisters out⟩ := by
  have hf := eval_call M input middle first hfirst
  have hs := eval_call N middle out second hsecond
  have he := sequence_eval (program M) (program N) _ _ _ _ _ hf hs
  exact he

end MachineCall
end QuartetApprox
