module

public import NetworkNodalBounds.Penalty
public import NetworkNodalBounds.Bounds

@[expose] public noncomputable section

open Finset
open scoped Classical

namespace NetworkNodalBoundsChallenge

attribute [local instance] Network.verticesFinite
variable {n : ℕ} {N M : Network n} {u v w : N.Vertex} {i j : Fin n}
open Network

theorem square_balance (m u t v k : ℕ) (ht : 5*k+u ≤ 4*m+5*t)
    (hv : v ≤ 8*m-3*u) :
    60*k*u + v^2 ≤ 64*m^2 + 300*t^2 := by
  have a := Nat.mul_le_mul_right u ht
  have b : 60*t*u ≤ 300*t^2 + 3*u^2 := by
    nlinarith [sq_nonneg ((10:ℤ)*t-u)]
  have c : v^2+48*m*u ≤ 64*m^2 + 9*u^2 := by
    by_cases h : 3*u ≤ 8*m
    · have h' : v+3*u ≤ 8*m := by omega
      nlinarith [Nat.pow_le_pow_left h' 2,Nat.zero_le (v*u)]
    have hzero : v = 0 := by omega
    rw [hzero]
    nlinarith [sq_nonneg ((8:ℤ)*m-3*u)]
  nlinarith

theorem balance (m b r k : ℕ) (hb : b ≤ r-1) :
    300*k*b + (slack m r)^2 ≤ 60*m*k + 64*m^2 + 300*(k+b-m)^2 := by
  by_cases h : 5*b ≤ m
  · have he : slack m r ≤ 8*m := Nat.sub_le _ _
    nlinarith [Nat.mul_le_mul_right k h,Nat.pow_le_pow_left he 2]
  have he := square_balance m (5*b-m) (k+b-m) (slack m r) k (by omega)
    (by unfold slack;omega)
  have hb' : 5*b ≤ m+(5*b-m) := by omega
  nlinarith [Nat.mul_le_mul_right k hb']

theorem allowance (hn : 2 ≤ n) (p : Plan n) (i : Fin n)
    (s : Finset (Fin n)) (hi : i ∉ s) :
    300 * (∑ j ∈ s, (p.net.split i j - 1)) + (slack (n-1) (p.order i).val)^2 ≤
      s.card * (300*(n-2) + 60*(n-1)) + 64*(n-1)^2 := by
  have hp := selected_penalty hn p i s hi
  have hh := balance (n-1) (p.extra i) (p.order i).val s.card (p.extra_le _)
  nlinarith

end NetworkNodalBoundsChallenge
