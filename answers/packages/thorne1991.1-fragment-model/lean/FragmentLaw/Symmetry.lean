module
public import FragmentLaw.Recursion
@[expose] public noncomputable section
namespace FragmentLaw
open Finset Real Filter Topology
open scoped Classical Matrix

theorem exchange {S T : Type} [Fintype S] [Fintype T] [DecidableEq S] [DecidableEq T]
    (E : Matrix S S ℝ ≃ₐ[ℝ] Matrix T T ℝ)
    (u b w : ℝ) (X Y Z : Matrix S S ℝ) (A B C : Matrix T T ℝ)
    (left : E X = B) (right : E Y = A) (both : E Z = C)
    (disjoint : B*A = A*B) (N : ℕ) :
    E (path (kernel u b w X Y Z) N) = path (kernel u b w A B C) N := by
  have step : E (kernel u b w X Y Z) = kernel u b w A B C := by
    simp only [kernel,map_add,map_smul,map_mul,left,right,both,disjoint]
    rw [add_comm (u • B)]
  simp only [path,map_sum,map_pow,step]

theorem link (ρ d s : ℝ) (hd : 0 ≤ d) (hs : 0 ≤ s)
    (hp : 0 ≤ ρ) (hρ : ρ < 1) (h : s+d ≤ 1) :
    let u := ρ*d
    let b := ρ*s*(1-u)
    let w := ρ*(1-s-d)*(1-u)
    0 ≤ u ∧ u < 1 ∧ 0 ≤ b ∧ 0 ≤ w ∧
      2*u+b+(w-u^2) = 1-(1-ρ)*(1-u) := by
  dsimp
  have hu : ρ*d < 1 := by nlinarith
  have e : 0 ≤ 1-ρ*d := sub_nonneg.mpr hu.le
  have t : 0 ≤ 1-s-d := by linarith
  exact ⟨by positivity,hu,by positivity,by positivity,by ring⟩

theorem extend (r : ℝ) (a f : ℕ → ℝ) (n : ℕ) :
    (∑ k ∈ range (n+1), geom r k * (∏ j ∈ range (k+1), f j) * a k) =
      f 0*((1-r)*a 0 + r*(∑ k ∈ range n, geom r k * (∏ j ∈ range (k+1), f (j+1)) * a (k+1))) := by
  rw [sum_range_succ',mul_add,mul_sum,add_comm]
  simp only [geom,pow_zero,mul_one,zero_add,prod_range_one]
  congr 1
  · ring
  · rw [mul_sum]
    apply sum_congr rfl
    intro k _
    rw [prod_range_succ',pow_succ]
    ring

end FragmentLaw
