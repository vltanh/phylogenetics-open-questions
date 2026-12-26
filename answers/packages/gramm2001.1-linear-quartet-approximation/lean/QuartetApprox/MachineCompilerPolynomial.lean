module
public import QuartetApprox.MachineCompilerInput
@[expose] public section
namespace QuartetApprox.WordProgram
variable {K : Nat} {Q : Type}

def compilerConstant (K C : Nat) : Nat := 8*(C+1)*(K+C+4)

/-- The proved tape overhead converts every polynomial word-step clock into
an explicit polynomial clock in the literal input length. -/
theorem compileClock_polynomial (K n C d : Nat) :
    compileClock (C*(n+1)^d) (n+(K+1)) ≤ compilerConstant K C*(n+1)^(2*d+2) := by
  let x := n+1
  let p := x^d
  let y := p*x
  have hx : 1 ≤ x := by dsimp [x]; omega
  have hp : 1 ≤ p := Nat.one_le_pow d x (by omega)
  have hpy : p ≤ y := by
    simpa only [Nat.mul_one] using Nat.mul_le_mul_left p hx
  have hxy : x ≤ y := by
    simpa only [Nat.one_mul] using Nat.mul_le_mul_right x hp
  have hy : 1 ≤ y := hx.trans hxy
  have hT : C*p ≤ C*y := Nat.mul_le_mul_left C hpy
  have hfirst : C*p+1 ≤ (C+1)*y := by
    calc
      _ ≤ C*y+y := Nat.add_le_add hT hy
      _ = _ := by ring
  have hlength : n+K+3 ≤ (K+4)*x := by
    dsimp [x]
    nlinarith [Nat.zero_le (K*n)]
  have hsecond : n+(K+1)+C*p+2 ≤ (K+C+4)*y := by
    calc
      _ = (n+K+3)+C*p := by omega
      _ ≤ (K+4)*y+C*y := Nat.add_le_add (hlength.trans (Nat.mul_le_mul_left (K+4) hxy)) hT
      _ = _ := by ring
  have hproduct := Nat.mul_le_mul (Nat.mul_le_mul_right 8 hfirst) hsecond
  have hpower : y^2=x^(2*d+2) := by
    dsimp [y,p]
    rw [← pow_succ,← pow_mul]
    congr 1
    ring
  change (C*p+1)*8*(n+(K+1)+C*p+2) ≤ compilerConstant K C*x^(2*d+2)
  calc
    _ ≤ ((C+1)*y)*8*((K+C+4)*y) := hproduct
    _ = compilerConstant K C*y^2 := by dsimp [compilerConstant]; ring
    _ = _ := by rw [hpower]

/-- A concrete finite word program with clock C(n+1)^d has an execution in
the original uniform Machine model with clock C'(n+1)^(2d+2). -/
theorem executes_poly [Fintype Q] (P : WordProgram K Q) (input out : List Bool) (C d : Nat)
    (h : P.run (C*(input.length+1)^d) (P.initialConfig input)=some out) :
    QuartetApprox.executes P.machine input out (compilerConstant K C*(input.length+1)^(2*d+2)) := by
  have he := executes P input out (C*(input.length+1)^d) h
  exact QuartetApprox.executes_mono _ _ _ _ _ (compileClock_polynomial K input.length C d) he

end QuartetApprox.WordProgram
