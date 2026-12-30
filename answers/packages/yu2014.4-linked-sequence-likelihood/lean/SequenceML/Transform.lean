module

public import SequenceML.Character

set_option autoImplicit false

@[expose] public section

namespace SequenceML
noncomputable section
open Finset
open scoped Classical

variable {n s : ℕ} {P : Type}


def factor (x r y : Alignment n s) : ℝ := (phase r x : ℝ) / ((4:ℝ)^s)^n * phase r y

lemma walk_formula (x y : Alignment n s) (tr : Trace n) :
    walk x tr y = ∑ r, factor x r y * moment r tr := by
  induction tr generalizing y with
  | nil =>
    simp only [walk,moment,List.map_nil,List.prod_nil,mul_one,factor,div_mul_eq_mul_div,
      ←sum_div,←Rat.cast_mul,←Rat.cast_sum,phase_orthogonal]
    by_cases k : x = y <;> simp [k]
  | cons a tr ih =>
    rcases a with ⟨b,t⟩
    simp only [walk,ih,mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun r _ => ?_
    have h := Proof.strand_transfer (freq r b) t
    change _ = factor x r y * (Real.exp (-(mismatch (freq r b) : ℝ)*t)*moment r tr)
    rw [←h, sum_mul,mul_sum]
    refine sum_congr rfl fun z _ => ?_
    rw [factor,factor,phase_translate,Rat.cast_mul]
    ring

lemma root_sum (r : Alignment n s) :
    ∑ z : Strand s, phase r (fun _ => z) = if ∑ i, r i = 0 then 4^s else 0 := by
  simp only [phase,← chars_sum]
  exact chars_total _

/-- `thm:fourier` All linked sites use the same trace, with one expansion in its joint attenuations. -/
theorem Proof.trace_likelihood {n s : ℕ} (x : Alignment n s) (tr : Trace n) :
    density x tr = ∑ r, (linearWeight x r : ℝ) * moment r tr := by
  simp only [density,walk_formula]
  rw [sum_comm,sum_div]
  refine sum_congr rfl fun r _ => ?_
  simp only [factor,←sum_mul,←mul_sum,←Rat.cast_sum,root_sum,linearWeight]
  by_cases k : ∑ i, r i = 0
  · simp [k]
    field_simp
  · simp [k]

lemma walk_product (x y : Alignment n s) (tr : Trace n) :
    walk x tr y = ∏ j, siteWalk (fun i => x i j) tr (fun i => y i j) := by
  induction tr generalizing y with
  | nil =>
    simp only [walk,siteWalk,prod_ite_zero]
    simp [funext_iff]
    exact if_congr forall_comm rfl rfl
  | cons a tr ih =>
    rcases a with ⟨b,t⟩
    simp only [walk,siteWalk,ih,increments,translate,Pi.add_apply,Pi.smul_apply,←prod_mul_distrib]
    rw [Fintype.prod_sum]

/-- `thm:sites` The conditional likelihood multiplies the site probabilities on one realized genealogy. -/
theorem Proof.shared_trace {n s : ℕ} (x : Alignment n s) (tr : Trace n) :
    density x tr = ∏ j, siteDensity (fun i => x i j) tr := by
  simp only [density,siteDensity,walk_product,prod_div_distrib,prod_const,card_univ,Fintype.card_fin]
  rw [Fintype.prod_sum]

end
end SequenceML
