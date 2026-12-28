module

public import ThinBinets.ChainData
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series

set_option autoImplicit false

@[expose] public section

namespace ThinBinets
noncomputable section
open scoped Classical
open Finset Function

variable {ι : Type} [Fintype ι]

theorem match_sum (w a : Word ι) :
    (agreement w a : ℝ) = ∑ i, hit (w i) (a i) := by
  simp [agreement,hit]

theorem zero_average (ι : Type) [Fintype ι] :
    (∑ w : Word ι, (agreement w 0 : ℝ)) =
    FieldSize (Word ι) * (FieldSize ι / 3) := by
  let bump (k : Fin 3) : Word ι := fun _ => k
  let a (w : Word ι) := (agreement w 0 : ℝ)
  have all (w : Word ι) : a w + a (w + bump 1) + a (w + bump 2) = FieldSize ι := by
    simp only [a,match_sum,← sum_add_distrib]
    have e (i : ι) : hit (w i) 0 + hit (w i + 1) 0 + hit (w i + 2) 0 = 1 := by
      generalize w i = v
      fin_cases v <;> norm_num [hit]
    simpa [FieldSize] using (sum_congr rfl fun i (_ : i ∈ univ) => e i)
  have u := congrArg (fun h : Word ι → ℝ => ∑ w, h w) (funext all)
  have shift (k : Fin 3) : ∑ w, a (w + bump k) = ∑ w, a w :=
    Equiv.sum_comp (Equiv.addRight (bump k)) a
  rw [sum_add_distrib,sum_add_distrib,shift,shift,sum_const,card_univ,nsmul_eq_mul] at u
  change (∑ w, a w) = (Fintype.card (Word ι) : ℝ) * (FieldSize ι / 3)
  linarith

theorem point_moment (a b : Fin 3) (r : ℝ) :
    (∑ x, Real.exp (r * (hit x a - hit x b))) ≤
      3 * Real.exp (r ^ 2 / 2 * (if a = b then 0 else 1)) := by
  have e : Real.exp r + Real.exp (-r) ≤ 2 * Real.exp (r^2 / 2) := by
    have h := Real.cosh_le_exp_half_sq r
    rw [Real.cosh_eq] at h
    linarith
  have p : 1 ≤ Real.exp (r^2 / 2) := Real.one_le_exp (by positivity)
  fin_cases a <;> fin_cases b <;>
    norm_num [hit, Fin.sum_univ_succ] <;> linarith

/-- `lem:jump` An exponential bound on the agreement difference depends only on the number of differing predictions. -/
theorem jump_moment (a b : Word ι) (r : ℝ) :
    ∑ w, Real.exp (r * deltaScore a b w) ≤
      FieldSize (Word ι) * Real.exp (r^2 / 2 * separation a b) := by
  have id (w : Word ι) : Real.exp (r * deltaScore a b w) =
      ∏ i, Real.exp (r * (hit (w i) (a i) - hit (w i) (b i))) := by
    rw [deltaScore,match_sum,match_sum,← sum_sub_distrib,mul_sum,Real.exp_sum]
  simp only [id]
  rw [← Fintype.prod_sum (fun i c => Real.exp (r * (hit c (a i) - hit c (b i))))]
  refine (prod_le_prod₀ (fun _ _ => sum_nonneg fun _ _ => (Real.exp_pos _).le)
    (fun i _ => point_moment (a i) (b i) r)).trans_eq ?_
  rw [prod_mul_distrib,prod_const,card_univ,← Real.exp_sum,← mul_sum]
  simp [separation,FieldSize,Word]

theorem tangent (r b x : ℝ) :
    Real.exp (r*b) * (r * (x-b)+1) ≤ Real.exp (r*x) := by
  refine (mul_le_mul_of_nonneg_left (Real.add_one_le_exp _) (Real.exp_pos _).le).trans_eq ?_
  rw [← Real.exp_add]
  congr 1
  ring

/-- `lem:select` A code for a data-dependent pair of predictions bounds its mean advantage. -/
theorem selected_jump {C : Type} [Fintype C]
    (c : Word ι → C) (a b : Word ι → Word ι)
    (e : ∀ u v, c u = c v → a u = a v ∧ b u = b v)
    {r t h : ℝ} (p : 0 < r) (rad : ∀ u, separation (a u) (b u) ≤ h)
    (sz : FieldSize C * Real.exp (r^2 / 2 * h) ≤ Real.exp (r*t)) :
    (∑ w, deltaScore (a w) (b w) w) ≤ FieldSize (Word ι) * t := by
  let y := invFun c
  let g (i : C) (w : Word ι) := Real.exp (r * deltaScore (a (y i)) (b (y i)) w)
  have u (i) : ∑ w, g i w ≤ FieldSize (Word ι) * Real.exp (r^2 / 2 * h) := by
    refine (jump_moment _ _ r).trans ?_
    apply mul_le_mul_of_nonneg_left _ (by unfold FieldSize; positivity)
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (rad _) (by positivity))
  have bnd : (∑ w, ∑ i, g i w) ≤ FieldSize (Word ι) * Real.exp (r*t) := by
    rw [sum_comm]
    refine (sum_le_sum fun i _ => u i).trans ?_
    rw [sum_const,card_univ,nsmul_eq_mul,mul_left_comm]
    exact mul_le_mul_of_nonneg_left sz (by unfold FieldSize; positivity)
  have l (w : Word ι) : Real.exp (r*t) * (r * (deltaScore (a w) (b w) w - t)+1) ≤ ∑ i, g i w := by
    obtain ⟨a₁,b₁⟩ := e (y (c w)) w (invFun_eq ⟨w,rfl⟩)
    have one := single_le_sum (f:=fun i => g i w)
      (fun i _ => (Real.exp_pos _).le) (mem_univ (c w))
    apply (tangent _ _ _).trans
    simpa only [g,a₁,b₁] using one
  have h₁ := (sum_le_sum (s:=univ) fun w _ => l w).trans bnd
  rw [← mul_sum,sum_add_distrib,← mul_sum,sum_sub_distrib,sum_const,
    sum_const,card_univ,nsmul_eq_mul,nsmul_eq_mul,mul_one,mul_comm (FieldSize _) (Real.exp _)] at h₁
  have h₂ := (mul_le_mul_iff_right₀ (Real.exp_pos _)).mp h₁
  unfold FieldSize at *
  exact le_of_not_gt fun h₃ => by linarith only [h₂,mul_pos p (sub_pos.mpr h₃)]

end
end ThinBinets
