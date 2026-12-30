module

public import SweepTracts.Crossing
public import SweepTracts.SweepWidth

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped BigOperators
open MeasureTheory

namespace SweepTracts

variable {I A : Type*} [Fintype I] [Fintype A] [DecidableEq I] [DecidableEq A] [Nontrivial A]
variable (w : I → A → ℝ) (hw : ∀ i, ∑ a, w i a = 1) (hn : ∀ i a, 0 ≤ w i a)
variable (σ : A → Bool) (last : I) (ρ : List (RootRows A I))
variable (S : Finset I) (r s z : List (A → I))
variable (h : branchValid w σ last ρ S (r ++ s ++ z))
variable (pick : (I → A) → A × A × A) (hp : terminal w S pick)

include h in
omit [Fintype I] in
theorem crossing_survival (x : I → A) (f : A) (hf : carriers x s Set.univ f)
    (t : ℝ) (ht : 0 ≤ t) (ht' : t ≤ 1) (a b : A) :
    stayApart (matrices (crossing w s x t) (r++s++z)) a b ≤
      (1-uniformCell A)^(r.length + z.length)*(1-t^(2*s.length)) := by
  rw [crossing_matrices w σ last ρ S r s z h,
      survival_concat _ _ _ _ _ (neutral_survival z.length)]
  have he (a b) : stayApart (s.map (markerRow t x)) a b ≤ 1-t^(2*s.length) :=
    preserved_pair t x s a b ht ht' ((founder x s _ f hf a trivial).trans
      (founder x s _ f hf b trivial).symm)
  have hv : 0 < nonmerge A := sub_pos.mpr (cell_range A).2
  have hu := survival_prefix r.length _ a b _ (sub_nonneg.mpr (pow_le_one₀ ht ht')) he
  refine le_trans (mul_le_mul_of_nonneg_right hu (pow_pos hv z.length).le) ?_
  rw [pow_add]
  unfold nonmerge uniformCell
  exact le_of_eq (by ring)

include hw hn h hp in
/-- `thm:threshold` Uniform sweep gain allowing both terminal and parental variation. -/
theorem sweep_gain (μ : (I → A) → ℝ) (hμ : founding s μ)
    (d : ℝ) (hd : 0 ≤ d) :
    let C := treeMatch σ last ρ (r ++ s ++ z) pick
    let p := neutralAgreement A (r ++ s ++ z).length
    1 - (1 - Real.exp (-d)^(2*s.length)) / (1-uniformCell A)^s.length ≤
      normalizedGain p (mean (sweepLaw w s μ) (future w (score C) d)) := by
  let C := treeMatch σ last ρ (r ++ s ++ z) pick
  let t := Real.exp (-d)
  let v := 1-uniformCell A
  let p := neutralAgreement A (r ++ s ++ z).length
  have ht := (Real.exp_pos (-d)).le
  have ht' := Real.exp_le_one_iff.mpr (neg_nonpos.mpr hd)
  have hv : 0 < v := sub_pos.mpr (cell_range A).2
  let b := v^(r.length + z.length)*(1-t^(2*s.length))
  have hx (x) (hx' : μ x ≠ 0) :
      1 - (2/3)*b ≤ mean (productLaw (crossing w s x t)) (score C) := by
    obtain ⟨f,hf⟩ := hμ.2.2 x hx'
    obtain ⟨h₁,h₂⟩ := crossing_tree w σ last ρ S r s z h x t pick hp
    have hmass := crossing_mass w hw s x t
    unfold C
    rw [tree_marker _ hmass σ last ρ _ S pick h₁ h₂]
    apply sub_le_sub_left
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    have hm := product_mass _ hmass
    refine le_trans (b := (∑ y, productLaw (crossing w s x t) y) * b) ?_ (by rw [hm,one_mul])
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum fun y _ => mul_le_mul_of_nonneg_left
      (crossing_survival w σ last ρ S r s z h x f hf t ht ht' _ _)
      (Finset.prod_nonneg fun i _ => crossing_nonneg w hn s x t ht ht' _ _)
  have hg : 1-(2/3)*b ≤ mean (sweepLaw w s μ) (future w (score C) d) := by
    rw [sweep_profile w hw]
    refine le_trans (b := (∑ x, μ x)*(1-(2/3)*b)) (by rw [hμ.2.1,one_mul]) ?_
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun x _ => ?_
    by_cases h₀ : μ x = 0
    · simp [h₀]
    exact mul_le_mul_of_nonneg_left (hx x h₀) (hμ.1 x)
  have hp' : 0 < 1-p := sub_pos.mpr (concordance_range A _).2
  have he : 1-p = 2/3 * v^(r.length+z.length) * v^s.length := by
    unfold p neutralAgreement v
    simp only [List.length_append,pow_add,sub_sub_cancel]
    ring
  change 1 - (1-t^(2*s.length)) / v^s.length ≤ (_ - p)/(1-p)
  rw [le_div_iff₀ hp',sub_mul,one_mul]
  have hcancel : (1-t^(2*s.length)) / v^s.length * (1-p) = 2/3*b := by
    rw [he]
    unfold b
    field_simp
  rw [hcancel]
  linarith only [hg]

end SweepTracts
