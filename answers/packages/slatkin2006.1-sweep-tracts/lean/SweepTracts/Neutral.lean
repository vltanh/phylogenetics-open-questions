module

public import SweepTracts.TreeCovariance
public import SweepTracts.NeutralWidth
public import SweepTracts.Killed

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped BigOperators
open MeasureTheory

namespace SweepTracts

variable {I A : Type*} [Fintype I] [Fintype A] [DecidableEq I] [DecidableEq A]

theorem concordance_range (A : Type*) [Fintype A] [Nontrivial A] (L : ℕ) :
    1/3 ≤ neutralAgreement A L ∧ neutralAgreement A L < 1 := by
  obtain ⟨h,h'⟩ := cell_range A
  unfold neutralAgreement
  constructor
  · linarith only [pow_le_one₀ (sub_nonneg.mpr h'.le) (sub_le_self 1 h.le) (n := L)]
  · linarith only [pow_pos (sub_pos.mpr h') L]

/-- `prop:killed` A discordant state is reachable when neutral concordance is below one. -/
theorem escape_from_mean (w : I → A → ℝ) (hn : ∀ i a, 0 ≤ w i a)
    (hw : ∀ i, ∑ a, w i a = 1) (C : (I → A) → Bool)
    (h : mean (productLaw w) (score C) < 1) : escape (jump w) C := by
  by_cases hh : ∃ x, C x = false ∧ ∀ i, 0 < w i (x i)
  · obtain ⟨x,hx,hp⟩ := hh
    exact jump_escape w hn C x hx hp
  exfalso
  apply h.not_ge
  rw [← product_mass w hw]
  refine Finset.sum_le_sum fun x _ => ?_
  cases he : C x
  · have hzero : ∃ i, w i (x i) = 0 := by
      by_contra! h'
      exact hh ⟨x,he,fun i => lt_of_le_of_ne (hn i (x i)) (h' i).symm⟩
    obtain ⟨i,hi⟩ := hzero
    have hz : productLaw w x = 0 := Finset.prod_eq_zero (Finset.mem_univ i) hi
    simp [hz]
  · simp [score,he]

/-- `thm:neutral` Neutral profile threshold and contiguous width bounds. -/
theorem neutral_chromosome [Nontrivial A] (w : I → A → ℝ)
    (hw : ∀ i, ∑ a, w i a = 1) (hn : ∀ i a, 0 ≤ w i a)
    (σ : A → Bool) (last : I) (ρ : List (RootRows A I)) (s : List (A → I))
    (S : Finset I) (pick : (I → A) → A × A × A)
    (h : branchValid w σ last ρ S s) (hp : terminal w S pick)
    (hJ : (1-uniformCell A)^ρ.length ≤ uniformCell A)
    (α : ℝ) (ha : 0 < α) (ha' : α < 1) :
    let C := treeMatch σ last ρ s pick
    let p := neutralAgreement A s.length
    let q := uniformCell A
    let ν := conditioned (productLaw w) C p
    let eqn := fun d => 0 < d ∧ mean ν (future w (score C) d) = p + α*(1-p)
    (∃! d, eqn d) ∧
    (∀ d, eqn d → d ≤ 12*q/(α*p*(1-p))) ∧
    (∀ z ≥ 0, ∀ r, ∃! u, killed (jump w) C z r u) ∧
    (∀ u, killed (jump w) C 0 (score C) u →
      2*mean ν u ≤ 26*q*Real.log q⁻¹ / ((1-q)*p*(1-p)^2)) := by
  let C := treeMatch σ last ρ s pick
  let p := neutralAgreement A s.length
  have hm : mean (productLaw w) (score C) = p := neutral_match w hw σ last ρ s S pick h hp
  have hv := neutral_tree_covariance w hw hn σ last ρ s S pick h hp
  obtain ⟨h₁,h₂⟩ := concordance_range A s.length
  have h₀ : 0 < p := lt_of_lt_of_le (by norm_num) h₁
  obtain ⟨hq,hq'⟩ := cell_range A
  refine ⟨neutral_threshold w hn hw C p _ hm h₀ ?_ ?_,?_,?_,?_⟩
  · exact lt_add_of_pos_right _ (mul_pos ha (sub_pos.mpr h₂))
  · linarith only [mul_lt_mul_of_pos_right ha' (sub_pos.mpr h₂)]
  · intro d hd
    refine threshold_bound _ _ p d α h₀ h₂ ha (hv d hd.1 hJ) ?_
    have he := conditional_profile _ _ _ _ (product_mass w hw) hm h₀
      (reset_reversible w hn d hd.1.le) (reset_mass w hw d)
    change neutralCov _ C p _ _ = _
    rw [show neutralCov (productLaw w) C p (future w (centered C p)) d =
        p * (mean (conditioned (productLaw w) C p) (future w (score C) d) - p) from he.symm]
    rw [show mean (conditioned (productLaw w) C p) (future w (score C) d) = _ from hd.2]
    unfold p
    ring
  · exact fun z hz r => killed_unique _ C z (jump_reversible w hn).2.1 hz
      (escape_from_mean w hn hw C (hm.trans_lt h₂)) r
  · exact fun u hu => neutral_width w hn hw C p u hm h₀ h₂ hu _ hq hq'
      (fun d hd => hv d hd hJ)

end SweepTracts
