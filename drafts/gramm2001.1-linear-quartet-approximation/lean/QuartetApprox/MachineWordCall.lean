module
public import QuartetApprox.MachineWordCallInput
public import QuartetApprox.MachineWordRegisters
@[expose] public section
namespace QuartetApprox.MachineCall
open WordProgram

/-- A real call to any supplied original-model machine, with literal bit
input and output, and empty work registers on return. -/
theorem eval_call (M : Machine) (input out : List Bool) (fuel : Nat)
    (hr : QuartetApprox.executes M input out fuel) :
    (program M).eval (200*(input.length+fuel+1)) ((program M).initialConfig input)=
      some ⟨.halt,initialRegisters out⟩ := by
  obtain ⟨cost,hcost,he⟩ := run_eval M fuel
    ⟨0,[],(input.map Symbol.bit).headD .blank,(input.map Symbol.bit).tail⟩ out hr
  have htrace := (input_eval M input cost).trans he
  have htail : input.tail.length ≤ input.length := by cases input <;> simp
  have hmap : (input.map Symbol.bit).tail.length=input.tail.length := by cases input <;> simp
  simp only [List.length_nil,hmap,Nat.zero_add] at hcost
  have hbound : 7*input.tail.length+6+cost ≤ 200*(input.length+fuel+1) := by omega
  have hp := (program M).eval_add_fuel (7*input.tail.length+6+cost)
    (200*(input.length+fuel+1)-(7*input.tail.length+6+cost)) _ _ htrace
  simpa only [Nat.add_sub_of_le hbound] using hp

theorem run_call (M : Machine) (input out : List Bool) (fuel : Nat)
    (hr : QuartetApprox.executes M input out fuel) :
    (program M).run (200*(input.length+fuel+1)) ((program M).initialConfig input)=some out := by
  rw [run_eq_eval,eval_call M input out fuel hr]
  simp [initialRegisters]

theorem callClock_polynomial (n C d : Nat) :
    200*(n+C*(n+1)^d+1) ≤ 200*(C+1)*(n+1)^(d+1) := by
  let x := n+1
  let p := x^d
  let y := p*x
  have hx : 1 ≤ x := by dsimp [x]; omega
  have hp : 1 ≤ p := Nat.one_le_pow d x (by omega)
  have hpy : p ≤ y := by simpa only [Nat.mul_one] using Nat.mul_le_mul_left p hx
  have hxy : x ≤ y := by simpa only [Nat.one_mul] using Nat.mul_le_mul_right x hp
  have hsum : n+C*p+1 ≤ (C+1)*y := by
    calc
      _ = x+C*p := by dsimp [x]; omega
      _ ≤ y+C*y := Nat.add_le_add hxy (Nat.mul_le_mul_left C hpy)
      _ = _ := by ring
  have h := Nat.mul_le_mul_left 200 hsum
  simpa only [y,p,x,← pow_succ,Nat.mul_assoc] using h

/-- A polynomial original-machine clock gives a polynomial concrete-word
call clock. The polynomial tape compiler can then be applied to any whole
program containing the call. -/
theorem eval_call_poly (M : Machine) (input out : List Bool) (C d : Nat)
    (hr : QuartetApprox.executes M input out (C*(input.length+1)^d)) :
    (program M).eval (200*(C+1)*(input.length+1)^(d+1)) ((program M).initialConfig input)=
      some ⟨.halt,initialRegisters out⟩ := by
  have he := eval_call M input out (C*(input.length+1)^d) hr
  have hb := callClock_polynomial input.length C d
  have hp := (program M).eval_add_fuel (200*(input.length+C*(input.length+1)^d+1))
    (200*(C+1)*(input.length+1)^(d+1)-200*(input.length+C*(input.length+1)^d+1)) _ _ he
  simpa only [Nat.add_sub_of_le hb] using hp

/-- A caller may place the call's four registers at any distinct fixed
positions. Every other register is preserved, including saved input and
the best candidate so far. -/
theorem eval_call_frame {K : Nat} (M : Machine) (slot : Fin 4 → Fin (K+1))
    (hi : Function.Injective slot) (frame : RegisterFile K)
    (input out : List Bool) (fuel : Nat) (hr : QuartetApprox.executes M input out fuel) :
    ((program M).mapRegisters slot).eval (200*(input.length+fuel+1))
        (((program M).initialConfig input).mapRegisters slot frame)=
      some ((⟨.halt,initialRegisters out⟩ : WordConfig 3 (MachineCallState M)).mapRegisters slot frame) := by
  rw [eval_mapRegisters _ slot hi frame,eval_call M input out fuel hr]
  rfl

end QuartetApprox.MachineCall
