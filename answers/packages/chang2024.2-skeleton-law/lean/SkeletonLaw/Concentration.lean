module
public import SkeletonLaw.Sectors
import Mathlib.Tactic
@[expose] public noncomputable section
namespace SkeletonLaw
open Finset Real Filter Topology
open scoped Classical

theorem defectTail (V : ℕ → ℝ) (m h : ℕ) (v D : ℝ) (hv : 1 < v)
    (pos : ∀ i ≤ m, 0 ≤ V i) (moment : series V m v ≤ D * series V m 1) :
    (∑ i ∈ (range (m+1)).filter (fun i => h ≤ i), V i) ≤
      D * series V m 1 / v^h := by
  have p := zero_lt_one.trans hv
  rw [le_div_iff₀ (by positivity),sum_mul,sum_filter]
  apply le_trans _ moment
  apply sum_le_sum
  intro i hi
  have g := pos i (Nat.le_of_lt_succ (mem_range.mp hi))
  split
  · rename_i t
    exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hv.le t) g
  exact mul_nonneg g (by positivity)

theorem compare (minimal full relaxed β L : ℝ) (p : 0 < full)
    (lo : exp (-(β*L)) * relaxed ≤ minimal) (hi : full ≤ relaxed) (cert : exp (β*L) < 30) :
    1/30 < minimal/full := by
  rw [lt_div_iff₀ p]
  have h : 1 / 30 < exp (-(β*L)) := by
    rw [exp_neg,← one_div]
    exact one_div_lt_one_div_of_lt (exp_pos _) cert
  exact (mul_lt_mul_of_pos_right h p).trans_le
    ((mul_le_mul_of_nonneg_left hi (exp_pos _).le).trans lo)

theorem productComparison (P : Profile) :
    partition P 0 ≤ partition P 1 ∧ partition P 1 ≤ 1 := by
  have g (i : ℕ) (hi : i ∈ P.rows) (j : ℕ) (hj : j ∈ P.blocks i) :
      factor P 0 i j ≤ factor P 1 i j := by
    unfold factor mass
    apply sum_le_sum
    intro o ho
    apply mul_le_mul_of_nonneg_left _ (P.nonneg i hi j hj o ho)
    unfold eventWeight
    apply mul_le_mul_of_nonneg_right _ (P.unit i hi j hj o ho).1
    rw [one_pow]
    exact pow_le_one₀ le_rfl zero_le_one
  constructor
  · unfold partition mass
    apply sum_le_sum
    intro i hi
    exact mul_le_mul_of_nonneg_left (prod_le_prod₀ (fun j hj =>
      (factorBounds P 0 le_rfl zero_le_one i hi j hj).1) (g i hi)) (P.pos i hi)
  · unfold partition mass
    refine le_trans ?_ P.norm.le
    apply sum_le_sum
    intro i hi
    apply mul_le_of_le_one_right (P.pos i hi)
    have k := factorBounds P 1 zero_le_one le_rfl i hi
    exact prod_le_one₀ (fun j hj => (k j hj).1) fun j hj => (k j hj).2.1

theorem changeLaw {I : Type*} (bad : Finset I) (w p : I → ℝ)
    (m base loss : ℝ) (comp : ∀ i ∈ bad, w i ≤ exp (base - m*loss) * p i)
    (norm : ∑ i ∈ bad, p i ≤ 1) :
    (∑ i ∈ bad, w i) / exp base ≤ exp (-(m*loss)) := by
  rw [div_le_iff₀ (exp_pos _),← exp_add,show -(m*loss)+base = base-m*loss by ring]
  have h := sum_le_sum comp
  rw [← mul_sum] at h
  exact h.trans (mul_le_of_le_one_right (exp_pos _).le norm)

theorem predictable (s : Finset ℕ) (p x y : ℕ → ℝ) (t b : ℝ)
    (hp : ∀ i ∈ s, 0 ≤ p i)
    (center : ∑ i ∈ s, p i * exp (t*x i) * y i = 0)
    (bound : ∀ i ∈ s, exp (t*y i) ≤ 1 + t*y i + b) :
    (∑ i ∈ s, p i * exp (t*(x i + y i))) ≤
      (∑ i ∈ s, p i * exp (t*x i)) * (1+b) := by
  calc
    _ ≤ ∑ i ∈ s, (p i * exp (t*x i) * (1+b) + (p i * exp (t*x i) * y i) * t) := by
      apply sum_le_sum
      intro i hi
      rw [mul_add,exp_add,← mul_assoc]
      apply le_trans (mul_le_mul_of_nonneg_left (bound i hi)
        (mul_nonneg (hp i hi) (exp_pos _).le))
      exact le_of_eq (by ring)
    _ = _ := by rw [sum_add_distrib,← sum_mul,← sum_mul,center]; ring

end SkeletonLaw
