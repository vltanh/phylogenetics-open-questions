import FourLeaf.Counting

namespace FourLeaf
open scoped BigOperators
open Filter

@[simp] theorem complete_leaves (r h : ℕ) : leaves (complete r h)=r^h := by
  induction h with
  | zero => simp
  | succ h ih => simp [complete,leaves,ih,pow_succ,Nat.mul_comm]

theorem complete_valid {r d : ℕ} (hr : 2≤ r) (hrd : r≤ d) (h : ℕ) :
    Valid d (complete r h) := by
  induction h with
  | zero => trivial
  | succ h ih => exact ⟨hr,hrd,fun _ => ih⟩

/-- Exact occurrence count in the complete four-ary tree. -/
theorem complete_four_count (h : ℕ) :
    copies (complete 4 h) =
      (5*((4:ℝ)^h)^4-21*((4:ℝ)^h)^3+16*(4:ℝ)^h)/210 := by
  induction h with
  | zero => norm_num [complete,copies]
  | succ h ih =>
    simp only [complete,copies,rootAlloc_eq_cross]
    simp only [complete_leaves,Nat.cast_pow,ih]
    simp only [cross,moment,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
    norm_num only [Nat.cast_ofNat]
    rw [pow_succ]
    ring

/-- Exact occurrence count in the complete five-ary tree. -/
theorem complete_five_count (h : ℕ) :
    copies (complete 5 h) =
      (6*((5:ℝ)^h)^4-31*((5:ℝ)^h)^3+25*(5:ℝ)^h)/248 := by
  induction h with
  | zero => norm_num [complete,copies]
  | succ h ih =>
    simp only [complete,copies,rootAlloc_eq_cross]
    simp only [complete_leaves,Nat.cast_pow,ih]
    simp only [cross,moment,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
    norm_num only [Nat.cast_ofNat]
    rw [pow_succ]
    ring

private lemma four_density_formula (h : ℕ) (hh : 3<(4:ℝ)^h) :
    density (complete 4 h) =
      ((4/7:ℝ)-(12/5)*((4:ℝ)^h)⁻¹+(64/35)*(((4:ℝ)^h)⁻¹)^3) /
      ((1-((4:ℝ)^h)⁻¹)*(1-2*((4:ℝ)^h)⁻¹)*(1-3*((4:ℝ)^h)⁻¹)) := by
  have hn : (4:ℝ)^h≠0 := ne_of_gt (by linarith : 0<(4:ℝ)^h)
  have h₁ : (4:ℝ)^h-1≠0 := by linarith
  have h₂ : (4:ℝ)^h-2≠0 := by linarith
  have h₃ : (4:ℝ)^h-3≠0 := by linarith
  unfold density
  rw [complete_four_count,complete_leaves]
  push_cast
  field_simp [hn,h₁,h₂,h₃]
  <;> ring

private lemma five_density_formula (h : ℕ) (hh : 3<(5:ℝ)^h) :
    density (complete 5 h) =
      ((18/31:ℝ)-3*((5:ℝ)^h)⁻¹+(75/31)*(((5:ℝ)^h)⁻¹)^3) /
      ((1-((5:ℝ)^h)⁻¹)*(1-2*((5:ℝ)^h)⁻¹)*(1-3*((5:ℝ)^h)⁻¹)) := by
  have hn : (5:ℝ)^h≠0 := ne_of_gt (by linarith : 0<(5:ℝ)^h)
  have h₁ : (5:ℝ)^h-1≠0 := by linarith
  have h₂ : (5:ℝ)^h-2≠0 := by linarith
  have h₃ : (5:ℝ)^h-3≠0 := by linarith
  unfold density
  rw [complete_five_count,complete_leaves]
  push_cast
  field_simp [hn,h₁,h₂,h₃]
  <;> ring

/-- The extremal four-ary construction has ordinary density tending to 4/7. -/
theorem complete_four_limit : Tendsto (fun h => density (complete 4 h)) atTop (nhds (4/7:ℝ)) := by
  have hn : Tendsto (fun h : ℕ => (4:ℝ)^h) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
  have hz : Tendsto (fun h : ℕ => ((4:ℝ)^h)⁻¹) atTop (nhds 0) :=
    tendsto_inv_atTop_zero.comp hn
  let f : ℝ → ℝ := fun z => ((4/7:ℝ)-(12/5)*z+(64/35)*z^3)/((1-z)*(1-2*z)*(1-3*z))
  have hf : ContinuousAt f 0 := by
    have hnum : ContinuousAt (fun z : ℝ => (4/7:ℝ)-(12/5)*z+(64/35)*z^3) 0 := by fun_prop
    have hden : ContinuousAt (fun z : ℝ => (1-z)*(1-2*z)*(1-3*z)) 0 := by fun_prop
    exact hnum.div hden (by norm_num)
  have heq : (fun h => density (complete 4 h)) =ᶠ[atTop] (fun h => f (((4:ℝ)^h)⁻¹)) := by
    filter_upwards [hn.eventually (eventually_gt_atTop (3:ℝ))] with h hh
    exact four_density_formula h hh
  have hlim := hf.tendsto.comp hz
  have hval : f 0=(4/7:ℝ) := by norm_num [f]
  rw [hval] at hlim
  exact hlim.congr' heq.symm

/-- The extremal five-ary construction has ordinary density tending to 18/31. -/
theorem complete_five_limit : Tendsto (fun h => density (complete 5 h)) atTop (nhds (18/31:ℝ)) := by
  have hn : Tendsto (fun h : ℕ => (5:ℝ)^h) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
  have hz : Tendsto (fun h : ℕ => ((5:ℝ)^h)⁻¹) atTop (nhds 0) :=
    tendsto_inv_atTop_zero.comp hn
  let f : ℝ → ℝ := fun z => ((18/31:ℝ)-3*z+(75/31)*z^3)/((1-z)*(1-2*z)*(1-3*z))
  have hf : ContinuousAt f 0 := by
    have hnum : ContinuousAt (fun z : ℝ => (18/31:ℝ)-3*z+(75/31)*z^3) 0 := by fun_prop
    have hden : ContinuousAt (fun z : ℝ => (1-z)*(1-2*z)*(1-3*z)) 0 := by fun_prop
    exact hnum.div hden (by norm_num)
  have heq : (fun h => density (complete 5 h)) =ᶠ[atTop] (fun h => f (((5:ℝ)^h)⁻¹)) := by
    filter_upwards [hn.eventually (eventually_gt_atTop (3:ℝ))] with h hh
    exact five_density_formula h hh
  have hlim := hf.tendsto.comp hz
  have hval : f 0=(18/31:ℝ) := by norm_num [f]
  rw [hval] at hlim
  exact hlim.congr' heq.symm

end FourLeaf
