import SackinProbabilities
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.SpecialFunctions.Log.Basic

namespace SackinProbabilities
open Finset

def convolution (f g : ℕ→ℚ) (t : ℕ) := ∑ p∈antidiagonal t,f p.1*g p.2

/-- Coefficients after independently filling 2^j bottom blocks of height h. -/
def blockCoefficient (h : ℕ) : ℕ→ℕ→ℚ
  | 0 => Z h
  | j+1 => convolution (blockCoefficient h j) (blockCoefficient h j)

/-- Product over the upper levels of the smallest (b=0) or largest (b=1)
possible root-split denominators in each dyadic block. -/
def attachmentProduct (b h : ℕ) : ℕ→ℚ
  | 0 => 1
  | j+1 => (attachmentProduct b h j)^2*((2:ℚ)^(h+j+1+b)-1)

private theorem ynonneg (z : Plane) : 0≤yule z := by
  induction z with
  | nil => decide
  | node u l r il ir => exact div_nonneg (mul_nonneg il ir) (by positivity)

theorem Z_nonneg (k t : ℕ) : 0≤Z k t := by
  rw [←yule_layer]
  exact sum_nonneg fun z _=>ynonneg z

theorem Z_outside {k t : ℕ} (hp : 2^k<t) : Z k t=0 := by
  have e : (layer k t).card=0 := by rw [layer_card,Nat.choose_eq_zero_of_lt hp]
  rw [←yule_layer,card_eq_zero.mp e,sum_empty]

private theorem coef_nonneg (h j t : ℕ) : 0≤blockCoefficient h j t := by
  induction j generalizing t with
  | zero => exact Z_nonneg .. 
  | succ j ih => exact sum_nonneg fun _ _=>mul_nonneg (ih _) (ih _)

theorem coef_outside (h j t : ℕ) (ht : 2^(h+j)<t) : blockCoefficient h j t=0 := by
  induction j generalizing t with
  | zero => exact Z_outside (by simpa using ht)
  | succ j ih =>
    rw [blockCoefficient,convolution]
    apply sum_eq_zero
    rintro ⟨a,b⟩ hp
    have eq := mem_antidiagonal.mp hp
    change blockCoefficient h j a*blockCoefficient h j b=0
    change 2^(h+j+1)<t at ht
    rw [pow_succ] at ht
    by_cases ha:2^(h+j)<a
    · rw [ih a ha,zero_mul]
    · rw [ih b (by omega),mul_zero]

theorem attach_pos (b h j : ℕ) : 0<attachmentProduct b h j := by
  induction j with
  | zero => norm_num [attachmentProduct]
  | succ j ih =>
    have ne : 1<(2:ℚ)^(h+j+1+b) := one_lt_pow₀ (by norm_num) (by omega)
    exact mul_pos (pow_pos ih _) (sub_pos.mpr ne)

private theorem scaled_convolution (c : ℚ) (f : ℕ→ℚ) (t : ℕ) :
    convolution (fun a=>c*f a) (fun a=>c*f a) t = c^2*convolution f f t := by
  unfold convolution
  rw [mul_sum]
  exact sum_congr rfl fun _ _=>by ring

private theorem convolution_monotone {f g : ℕ→ℚ} (h : ∀ a, f a≤g a) (p : ∀ a,0≤f a) (t : ℕ) :
    convolution f f t ≤ convolution g g t :=
  sum_le_sum fun _ _=>mul_le_mul (h _) (h _) (p _) ((p _).trans (h _))

/-- Exact finite-block bounds, uniformly in the total budget (including empty layers).
At level r the denominators lie between 2^r−1 and 2^(r+1)−1. -/
theorem finite_block_bounds (h j t : ℕ) :
    attachmentProduct 0 h j * Z (h+j) t ≤ blockCoefficient h j t ∧
    blockCoefficient h j t ≤ attachmentProduct 1 h j * Z (h+j) t := by
  induction j generalizing t with
  | zero => simp [attachmentProduct,blockCoefficient]
  | succ j ih =>
    by_cases outside:2^(h+(j+1))<t
    · rw [coef_outside h _ _ outside,Z_outside outside]; simp
    · have sz : (t:ℚ)≤(2:ℚ)^(h+j+1) := by exact_mod_cast Nat.le_of_not_gt outside
      have pos : 1<(2:ℚ)^(h+j+1) := one_lt_pow₀ (by norm_num) (by omega)
      have den : 0<(2:ℚ)^(h+j+1)+t-1 := by linarith [show 0≤(t:ℚ) by positivity]
      have eq : (2^(h+j+1)+(t:ℚ)-1)*Z (h+j+1) t=convolution (Z (h+j)) (Z (h+j)) t := by
        rw [Z,mul_div_cancel₀ _ (ne_of_gt den)]; rfl
      have l := convolution_monotone (fun a=>(ih a).1)
        (fun a=>mul_nonneg (attach_pos 0 h j).le (Z_nonneg _ a)) t
      have u := convolution_monotone (fun a=>(ih a).2) (coef_nonneg h j) t
      rw [scaled_convolution,←eq] at l u
      change attachmentProduct 0 h (j+1) * Z (h+j+1) t ≤ _ ∧ _ ≤ attachmentProduct 1 h (j+1)*Z (h+j+1) t
      have zn := Z_nonneg (h+j+1) t
      constructor
      · apply le_trans _ l
        simp only [attachmentProduct,Nat.add_zero,mul_assoc]
        gcongr
        linarith
      · apply le_trans u
        simp only [attachmentProduct,pow_succ (2:ℚ) (h+j+1),mul_assoc]
        gcongr
        linarith


/-- Multiplicative width between the extreme attachment denominators. -/
theorem attachment_ratio (h j : ℕ) : attachmentProduct 1 h j ≤
    (3:ℚ)^(2^j-1)*attachmentProduct 0 h j := by
  induction j with
  | zero => simp [attachmentProduct]
  | succ j ih =>
    have pp : 0<2^j := by positivity
    have e : 2^(j+1)-1=(2^j-1)+(2^j-1)+1 := by rw [pow_succ]; omega
    have b : 2≤(2:ℚ)^(h+j+1) := by
      rw [pow_succ]
      have t : 1≤(2:ℚ)^(h+j) := one_le_pow₀ (by norm_num)
      linarith
    have s : (2:ℚ)^(h+j+1+1)-1≤3*((2:ℚ)^(h+j+1)-1) := by rw [pow_succ]; linarith
    change _^2*((2:ℚ)^(h+j+1+1)-1)≤(3:ℚ)^(2^(j+1)-1)*(_^2*((2:ℚ)^(h+j+1)-1))
    rw [e,pow_succ (3:ℚ),pow_add (3:ℚ)]
    calc
      _ ≤ ((3:ℚ)^(2^j-1)*attachmentProduct 0 h j)^2 * (3*((2:ℚ)^(h+j+1)-1)) := by
        exact mul_le_mul (pow_le_pow_left₀ (attach_pos ..).le ih 2) s (by linarith [one_le_pow₀ (a:=(2:ℚ)) (n:=h+j+1+1) (by norm_num)]) (sq_nonneg _)
      _ = _ := by ring

open Filter Topology Real

private theorem dyadic_rec (k : ℕ) : Z (k+1) 0=Z k 0^2/((2:ℚ)^(k+1)-1) := by
  simp [Z,pow_two]

private theorem dyadic_pos (k : ℕ) : 0<Z k 0 := by
  induction k with
  | zero => norm_num [Z]
  | succ k ih => rw [dyadic_rec]; exact div_pos (pow_pos ih 2) (sub_pos.mpr (one_lt_pow₀ (by norm_num) (by omega)))

noncomputable def dyadicTerm (r : ℕ) : ℝ := Real.log ((2:ℝ)^(r+1)-1)/2^(r+1)

theorem dyadic_log (k : ℕ) : Real.log (Z k 0 : ℝ)/(2:ℝ)^k =
    -(∑ r∈range k,dyadicTerm r) := by
  induction k with
  | zero => norm_num [Z]
  | succ k ih =>
    have pos := dyadic_pos k
    have qpos : (0:ℝ)<(Z k 0:ℝ) := by exact_mod_cast pos
    have dp : 0<(2:ℝ)^(k+1)-1 := sub_pos.mpr (one_lt_pow₀ (by norm_num) (by omega))
    rw [dyadic_rec]
    push_cast
    rw [Real.log_div (pow_ne_zero _ qpos.ne') dp.ne',Real.log_pow,sum_range_succ,neg_add]
    rw [←ih]
    dsimp [dyadicTerm]
    rw [pow_succ]
    ring

theorem dyadic_summable : Summable dyadicTerm := by
  have geom : Summable (fun r : ℕ=>(1/2:ℝ)^r) := summable_geometric_of_lt_one (by norm_num) (by norm_num)
  have rg : Summable (fun r : ℕ=>(r:ℝ)*(1/2:ℝ)^r) := by
    simpa using summable_pow_mul_geometric_of_norm_lt_one 1 (r:=(1/2:ℝ)) (by norm_num)
  apply Summable.of_nonneg_of_le (f := fun r : ℕ=> ((r:ℝ)*(1/2:ℝ)^r+(1/2:ℝ)^r)*Real.log 2)
  · intro r
    have hi : 2≤(2:ℝ)^(r+1) := by rw [pow_succ]; linarith [one_le_pow₀ (a:=(2:ℝ)) (n:=r) (by norm_num)]
    exact div_nonneg (Real.log_nonneg (by linarith)) (by positivity)
  · intro r
    have hi : 2≤(2:ℝ)^(r+1) := by rw [pow_succ]; linarith [one_le_pow₀ (a:=(2:ℝ)) (n:=r) (by norm_num)]
    have le : Real.log ((2:ℝ)^(r+1)-1) ≤ Real.log ((2:ℝ)^(r+1)) :=
      Real.log_le_log (by linarith) (by linarith)
    dsimp [dyadicTerm]
    rw [div_le_iff₀ (by positivity)]
    calc
      _ ≤ _ := le
      _ ≤ _ := by
        rw [Real.log_pow,pow_succ,div_pow,one_pow]; push_cast
        have l := Real.log_nonneg (by norm_num : (1:ℝ)≤2)
        have v : 0<(2:ℝ)^r := by positivity
        field_simp [v.ne']
        apply (le_div_iff₀ v).mpr
        nlinarith [mul_nonneg (show 0≤(r:ℝ) by positivity) l, mul_nonneg (show 0≤(r:ℝ) by positivity) (mul_nonneg l v.le), mul_nonneg l v.le]
  · exact (rg.add geom).mul_right _

/-- Exponential rate of the minimum atom on the complete-tree subsequence. -/
theorem dyadic_yule_rate : Tendsto (fun k : ℕ=>Real.log (Z k 0 : ℝ)/(2:ℝ)^k) atTop
    (𝓝 (-(∑' r,dyadicTerm r))) := by
  simp_rw [dyadic_log]
  exact dyadic_summable.hasSum.tendsto_sum_nat.neg

end SackinProbabilities
