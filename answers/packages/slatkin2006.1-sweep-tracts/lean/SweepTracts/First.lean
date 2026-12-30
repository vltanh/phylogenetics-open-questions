module

public import SweepTracts.Gain

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped BigOperators
open MeasureTheory

namespace SweepTracts

variable {I A : Type*} [Fintype I] [Fintype A] [DecidableEq I] [DecidableEq A]

/-- `prop:profile` Existence of a first crossing. -/
theorem first_threshold (w : I → A → ℝ) (C : (I → A) → Bool)
    (ν : (I → A) → ℝ) (hν : ∑ x, ν x = 1)
    (b : ℝ) (h₀ : mean (productLaw w) (score C) < b) (h₁ : b < mean ν (score C)) :
    ∃ d, IsLeast {d : ℝ | 0 < d ∧ mean ν (future w (score C) d) = b} d := by
  let P := linkage w C ν
  have hp := profile_polynomial w C ν hν
  obtain ⟨hf,hne⟩ := finite_thresholds P b ((hp 0).2.1.trans_lt h₀)
    (h₁.trans_eq (hp 0).2.2.symm)
  obtain ⟨x,hx⟩ := hne
  have hne' : hf.toFinset.Nonempty := ⟨x,hf.mem_toFinset.mpr hx⟩
  let t := hf.toFinset.max' hne'
  have ht : t ∈ {u ∈ Set.Ioo (0:ℝ) 1 | P.eval u = b} :=
    hf.mem_toFinset.mp (Finset.max'_mem _ hne')
  refine ⟨-Real.log t,⟨neg_pos.mpr (Real.log_neg ht.1.1 ht.1.2),?_⟩,?_⟩
  · rw [← (hp _).1,neg_neg,Real.exp_log ht.1.1]
    exact ht.2
  · intro d hd
    have ht' : Real.exp (-d) ∈ hf.toFinset := hf.mem_toFinset.mpr
      ⟨⟨Real.exp_pos _,Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hd.1)⟩,(hp d).1.trans hd.2⟩
    have he : Real.exp (-d) ≤ t := Finset.le_max' _ _ ht'
    have hl := Real.log_le_log (Real.exp_pos _) he
    rw [Real.log_exp] at hl
    linarith

variable [Nontrivial A]
variable (w : I → A → ℝ) (hw : ∀ i, ∑ a, w i a = 1) (hn : ∀ i a, 0 ≤ w i a)
variable (σ : A → Bool) (last : I) (ρ : List (RootRows A I))
variable (S : Finset I) (r s z : List (A → I))
variable (h : branchValid w σ last ρ S (r ++ s ++ z))
variable (pick : (I → A) → A × A × A) (hp : terminal w S pick)
variable (μ : (I → A) → ℝ) (hμ : founding s μ)

include hw hn h hp hμ in
/-- `thm:threshold` Agreement at the selected site. -/
theorem sweep_centre :
    mean (sweepLaw w s μ) (score (treeMatch σ last ρ (r++s++z) pick)) = 1 := by
  let C := treeMatch σ last ρ (r++s++z) pick
  let p := neutralAgreement A (r++s++z).length
  have hg := sweep_gain w hw hn σ last ρ S r s z h pick hp μ hμ 0 le_rfl
  simp only [neg_zero,Real.exp_zero,one_pow,sub_self,zero_div,sub_zero,
    normalizedGain,funext (reset_zero w (score (treeMatch σ last ρ (r++s++z) pick)))] at hg
  have hle : mean (sweepLaw w s μ) (score C) ≤ 1 := by
    refine le_trans ?_ (sweep_mass w hw s μ hμ).le
    exact Finset.sum_le_sum fun x _ => mul_le_of_le_one_right
      (sweep_nonneg w hn s μ hμ _) (by unfold score; split <;> norm_num)
  have hm := (le_div_iff₀ (show 0 < 1-p from sub_pos.mpr (concordance_range A _).2)).mp hg
  exact le_antisymm hle (by unfold C p at *; linarith only [hm])

include hw hn h hp hμ in
/-- `thm:threshold` Lower bound on the first threshold crossing. -/
theorem sweep_first (hB : 0 < s.length) (α : ℝ) (ha : 0 < α) (ha' : α < 1) :
    let C := treeMatch σ last ρ (r++s++z) pick
    let p := neutralAgreement A (r++s++z).length
    ∃ d : ℝ, IsLeast {d : ℝ | 0 < d ∧
      mean (sweepLaw w s μ) (future w (score C) d) = p + α*(1-p)} d ∧
      (1-α)*(1-uniformCell A)^s.length/(2*s.length) ≤ d := by
  let C := treeMatch σ last ρ (r++s++z) pick
  let p := neutralAgreement A (r++s++z).length
  have h₀ : mean (productLaw w) (score C) = p :=
    neutral_match w hw σ last ρ _ S pick h hp
  have h₁ : mean (sweepLaw w s μ) (score C) = 1 :=
    sweep_centre w hw hn σ last ρ S r s z h pick hp μ hμ
  have hp' : 0 < 1-p := sub_pos.mpr (concordance_range A _).2
  obtain ⟨d,hd⟩ := first_threshold w C _ (sweep_mass w hw s μ hμ) (p+α*(1-p))
    (by rw [h₀]; exact lt_add_of_pos_right _ (mul_pos ha hp'))
    (by rw [h₁]; linarith only [mul_lt_mul_of_pos_right ha' hp'])
  refine ⟨d,hd,sweep_threshold s.length _ d α hB (sub_pos.mpr (cell_range A).2) ?_⟩
  refine le_trans (sweep_gain w hw hn σ last ρ S r s z h pick hp μ hμ d hd.1.1.le) ?_
  change normalizedGain p (mean (sweepLaw w s μ) (future w (score C) d)) ≤ α
  rw [normalizedGain,hd.1.2,add_sub_cancel_left,mul_div_cancel_right₀ _ hp'.ne']

end SweepTracts
