module

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Tactic

/-! Exact primal and dual certificates for a pair of topology cones in cord coordinates.
Nonnegative columns encode extra internal lengths on the target and rival. Unrestricted
columns encode differences of pendant lengths. -/
@[expose] public section
namespace TripletStability.Margin

variable {C I P : Type*} [Fintype C] [Fintype I] [Fintype P]

def residual (h : C → ℝ) (M : C → I → ℝ) (B : C → P → ℝ)
    (x : I → ℝ) (z : P → ℝ) (c : C) :=
  h c + (∑ i, M c i * x i) + ∑ j, B c j * z j

def Feasible (h : C → ℝ) (M : C → I → ℝ) (B : C → P → ℝ) (r : ℝ) : Prop :=
  ∃ (x : I → ℝ) (z : P → ℝ), (∀ i, 0 ≤ x i) ∧ ∀ c, |residual h M B x z c| ≤ r

structure Dual (M : C → I → ℝ) (B : C → P → ℝ) (y : C → ℝ) : Prop where
  norm : ∑ c, |y c| ≤ 1
  internal : ∀ i, 0 ≤ ∑ c, y c * M c i
  pendant : ∀ j, ∑ c, y c * B c j = 0

private theorem transpose {J : Type*} [Fintype J] (A : C → J → ℝ) (w : J → ℝ) (y : C → ℝ) :
    ∑ c, y c * ∑ j, A c j * w j = ∑ j, (∑ c, y c * A c j)*w j := by
  simp only [Finset.mul_sum,Finset.sum_mul]
  rw [Finset.sum_comm]
  simp only [mul_assoc]

theorem dual_lower {h : C → ℝ} {M : C → I → ℝ} {B : C → P → ℝ} {y : C → ℝ} (hy : Dual M B y)
    {r : ℝ} (hr : 0 ≤ r) (fit : Feasible h M B r) : ∑ c, y c * h c ≤ r := by
  obtain ⟨x,z,hx,hz⟩ := fit
  have idd : ∑ c, y c * residual h M B x z c =
      (∑ c, y c*h c) + (∑ i, (∑ c, y c*M c i)*x i) := by
    simp only [residual,mul_add,Finset.sum_add_distrib,transpose,hy.pendant,zero_mul,Finset.sum_const_zero,add_zero]
  have lo : (∑ c, y c*h c) ≤ ∑ c, y c * residual h M B x z c := by
    rw [idd]
    exact le_add_of_nonneg_right (Finset.sum_nonneg (fun i _ => mul_nonneg (hy.internal i) (hx i)))
  calc
    _ ≤ _ := lo
    _ ≤ ∑ c, |y c| * r := Finset.sum_le_sum fun c _ => calc
      _ ≤ |y c*residual h M B x z c| := le_abs_self _
      _ = _ := abs_mul _ _
      _ ≤ _ := mul_le_mul_of_nonneg_left (hz _) (abs_nonneg _)
    _ ≤ r := by rw [← Finset.sum_mul]; simpa using mul_le_mul_of_nonneg_right hy.norm hr

/-- A feasible primal witness and a matching dual witness prove an exact radius,
including its endpoint, for all positive and zero tolerances. -/
theorem exact_threshold {h : C → ℝ} {M : C → I → ℝ} {B : C → P → ℝ} {y : C → ℝ}
    (hy : Dual M B y) {g : ℝ} (attained : Feasible h M B g) (matchValue : ∑ c, y c*h c = g)
    (r : ℝ) (hr : 0 ≤ r) : Feasible h M B r ↔ g ≤ r := by
  constructor
  · exact fun f => matchValue ▸ dual_lower hy hr f
  · intro le
    obtain ⟨x,z,hx,hz⟩ := attained
    exact ⟨x,z,hx,fun c => (hz c).trans le⟩

omit [Fintype C] in
theorem noise_ball_intersection (a b : C → ℝ) (ε : ℝ) :
    (∃ z : C → ℝ, (∀ c, |a c-z c| ≤ ε) ∧ ∀ c, |b c-z c| ≤ ε) ↔
      ∀ c, |a c-b c| ≤ 2*ε := by
  constructor
  · rintro ⟨z,ha,hb⟩ c
    have t := abs_sub_le (a c) (z c) (b c)
    rw [abs_sub_comm (z c) (b c)] at t
    linarith [ha c,hb c]
  · intro h
    refine ⟨fun c=>(a c+b c)/2,?_,?_⟩
    · intro c
      rw [show a c-(a c+b c)/2=(a c-b c)/2 by ring,abs_div,abs_of_nonneg (by norm_num : (0:ℝ)≤2)]
      linarith [h c]
    · intro c
      rw [show b c-(a c+b c)/2=(b c-a c)/2 by ring,abs_div,abs_of_nonneg (by norm_num : (0:ℝ)≤2),abs_sub_comm]
      linarith [h c]

end TripletStability.Margin
