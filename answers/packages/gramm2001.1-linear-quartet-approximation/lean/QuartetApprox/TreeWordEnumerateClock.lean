module
public import QuartetApprox.TreeWordEnumerateData
@[expose] public section
namespace QuartetApprox.TreeWordEnumerate
open WordProgram

/-- Explicit fixed-width polynomial overhead for the actual nested loops. -/
theorem clock_polynomial (w S C d : Nat) :
    clock w S (C*(S+1)^d)≤(C+31*w)*(S+1)^(d+w) := by
  induction w with
  | zero => simp [clock]
  | succ w ih =>
    have base : 1≤S+1 := by omega
    have hp : 1≤(S+1)^(d+w) := Nat.one_le_pow _ _ base
    have hx : S+1≤(S+1)^(d+w+1) := by
      rw [pow_succ]
      simpa only [Nat.one_mul] using Nat.mul_le_mul_right (S+1) hp
    have body := Nat.mul_le_mul_left S ih
    have prod := Nat.mul_le_mul_left ((C+31*w)*(S+1)^(d+w)) (show S≤S+1 by omega)
    have overhead := Nat.mul_le_mul_left 31 hx
    simp only [clock]
    rw [show d+(w+1)=d+w+1 by omega,pow_succ]
    nlinarith

theorem nested_finite {K : Nat} {Q : Type} [Finite Q] (P : WordProgram K Q)
    (layers : List (Layer K)) : Finite (nested P layers).1 := by
  induction layers with
  | nil => exact inferInstanceAs (Finite Q)
  | cons l ls ih =>
    letI : Finite (nested P ls).1 := ih
    letI : Fintype (nested P ls).1 := Fintype.ofFinite _
    change Finite (Control (rangeProgram (nested P ls).2 ![l.bound,l.counter,l.temp] l.index))
    infer_instance

end QuartetApprox.TreeWordEnumerate
