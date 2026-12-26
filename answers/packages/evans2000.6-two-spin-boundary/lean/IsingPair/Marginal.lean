module
public import IsingPair.Screen
import Mathlib.Tactic
public section
namespace IsingPair

/-- Spin-flip symmetry annihilates the odd Fourier coefficients. The constant
and the three ordinary pair correlations determine the whole table. -/
theorem triple_marginal (p : Bool → Bool → Bool → ℝ)
    (flip : ∀ x y z, p (!x) (!y) (!z) = p x y z)
    (norm : moment p (fun _ _ _ => 1) = 1) (x y z : Bool) :
    p x y z = atom (moment p (fun x y _ => spin x *spin y))
      (moment p (fun x _ z => spin x*spin z)) (moment p (fun _ y z => spin y*spin z)) x y z := by
  have f0 := flip false false false
  have f1 := flip false false true
  have f2 := flip false true false
  have f3 := flip false true true
  simp only [Bool.not_false,Bool.not_true] at f0 f1 f2 f3
  simp only [moment,Fintype.sum_bool,mul_one] at norm
  cases x <;> cases y <;> cases z <;>
    simp only [atom,moment,Fintype.sum_bool,spin,Bool.false_eq_true,ite_false,ite_true,
      mul_neg_one,mul_one,neg_neg] <;> linarith only [f0,f1,f2,f3,norm]

theorem marginal_bound (p : Bool → Bool → Bool → ℝ)
    (flip : ∀ x y z, p (!x) (!y) (!z) = p x y z)
    (norm : moment p (fun _ _ _ => 1) = 1) (r : Correlations)
    (xy : moment p (fun x y _ => spin x*spin y) = r.b)
    (xz : moment p (fun x _ z => spin x*spin z) = r.c)
    (yz : moment p (fun _ y z => spin y*spin z) = r.t) :
    binaryInformation (fun x (o : Bool × Bool) => p x o.1 o.2) ≤ phi r.b+phi r.c-phi (r.b*r.c) := by
  have clock (x y z : Bool) : p x y z = atom r.b r.c r.t x y z := by
    simpa only [xy,xz,yz] using triple_marginal p flip norm x y z
  simp only [clock,triple_information]
  exact sharp_pair_bound r

end IsingPair
