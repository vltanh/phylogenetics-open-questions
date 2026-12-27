module
public import BranchNoise.Divergence
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
@[expose] public noncomputable section
namespace BranchNoise
open Finset Filter Topology Real
open scoped Classical

theorem poisson (r μ V C X Y Z : ℝ)
    (a : X = r*μ) (b : Y = r*μ+r^2*(V+μ^2)) (c : Z = r^2*(C+μ^2)) :
    Y-X^2 = r*μ+r^2*V ∧ Z-X^2 = r^2*C ∧ (Y+Y-2*Z)/2 = r*μ+r^2*(V-C) := by
  rw [a,b,c]
  exact ⟨by ring, by ring, by ring⟩

theorem scatter {I : Type} [Fintype I] (v : I → ℝ) (m : ℝ)
    (hm : ∑ i, v i = Fintype.card I * m) :
    (∑ i, ∑ j, (v i-v j)^2) = 2*(Fintype.card I:ℝ)*∑ i, (v i-m)^2 := by
  simp only [sub_sq, sum_add_distrib, sum_sub_distrib, sum_const, ← mul_sum,
    nsmul_eq_mul, card_univ, ← sum_mul, hm]
  ring

theorem polar (a b p q : ℝ) (symm : p=q) :
    ((a+b+p+q)-(a+b-p-q))/4 = p := by
  rw [symm]
  ring

theorem shortPoint (x d t : ℝ) (hx : 0 ≤ x) (ht : t ≤ d) :
    exp (-x*d) * (exp (-t) * (spanMean d t)^2) ≤
      exp (-(1+x)*t) * (spanMean d t)^2 := by
  rw [← mul_assoc, ← exp_add]
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  rw [Real.exp_le_exp]
  nlinarith

theorem quadrature (x d V C : ℝ) (hx : 0 ≤ x)
    (t w : ℕ → ℕ → ℝ) (ht : ∀ m i, i < m → t m i ≤ d)
    (hw : ∀ m i, i < m → 0 ≤ w m i)
    (var : Tendsto (fun m => ∑ i ∈ range m,
      w m i * (exp (-(t m i)) * (spanMean d (t m i))^2)) atTop (𝓝 V))
    (A : ℝ) (joint : Tendsto (fun m => ∑ i ∈ range m,
      w m i * (exp (-(1+x)*t m i) * (spanMean d (t m i))^2)) atTop (𝓝 A))
    (low : A ≤ C) : exp (-x*d)*V ≤ C := by
  refine le_trans (le_of_tendsto_of_tendsto (var.const_mul _) joint ?_) low
  apply Eventually.of_forall
  intro m
  dsimp only
  rw [Finset.mul_sum]
  apply sum_le_sum
  intro i hi
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left (shortPoint x d _ hx (ht m i (mem_range.mp hi)))
    (hw m i (mem_range.mp hi))

theorem necessary (x d θ V C : ℝ) (hd : 0 < d) (hv : 0 < V)
    (lower : exp (-x*d)*V ≤ C) (crossed : C ≤ θ*V) :
    -log θ/d ≤ x := by
  have y : exp (-x*d) ≤ θ := (mul_le_mul_iff_left₀ hv).mp (lower.trans crossed)
  have z := Real.log_le_log (exp_pos _) y
  rw [Real.log_exp] at z
  exact (div_le_iff₀ hd).mpr (by linarith)

end BranchNoise
