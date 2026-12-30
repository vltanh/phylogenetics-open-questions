module

public import SweepTracts.Swept
public import SweepTracts.Rates

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped BigOperators
open MeasureTheory

namespace SweepTracts

variable {I A : Type*} [Fintype I] [Fintype A] [DecidableEq I] [DecidableEq A]

theorem reach_positive (w : I → A → ℝ) (hn : ∀ i a, 0 ≤ w i a)
    (C : (I → A) → Bool) (u : (I → A) → ℝ) (hu : killed (jump w) C 0 (score C) u)
    (p : ℝ) (hp : mean (productLaw w) (score C) = p) (hp' : 0 < p) :
    0 < mean (conditioned (productLaw w) C p) u := by
  have hr := jump_reversible w hn
  have hi := reach_nonnegative w hn C u hu
  refine Finset.sum_pos' (fun x _ => mul_nonneg
    (div_nonneg (mul_nonneg (hr.1 _) (by unfold score; split <;> norm_num)) hp'.le)
    (hi x)) ?_
  obtain ⟨x,hx,he⟩ := Finset.exists_ne_zero_of_sum_ne_zero (show
    (∑ x, productLaw w x * score C x) ≠ 0 from hp.trans_ne hp'.ne')
  have hc : C x = true := by by_contra h; simp [score,h] at he
  refine ⟨x,hx,mul_pos (div_pos ?_ hp') ?_⟩
  · rw [show score C x = 1 by simp [score,hc],mul_one]
    exact lt_of_le_of_ne (hr.1 x) (mul_ne_zero_iff.mp he).1.symm
  · by_contra! h
    have hl : lap (jump w) u x ≤ 0 := Finset.sum_nonpos fun y _ =>
      mul_nonpos_of_nonneg_of_nonpos (hr.2.1 _ _) (sub_nonpos.mpr (h.trans (hi y)))
    have h₁ := hu x
    simp [hc,score] at h₁
    linarith

/-- `thm:comparison` Finite chromosome theorem for both width statistics. -/
theorem hard_sweep_comparison [Nontrivial A] (w : I → A → ℝ)
    (hw : ∀ i, ∑ a, w i a = 1) (hn : ∀ i a, 0 ≤ w i a)
    (σ : A → Bool) (last : I) (ρ : List (RootRows A I))
    (S : Finset I) (r s z l l' : List (A → I)) (a b : A) (c : (I → A) → A)
    (h : branchValid w σ last ρ S (r++s++z))
    (hp : terminal w S (paths l l' a b c)) (hl : spaces l ∪ spaces l' ⊆ S)
    (hh : l'.length = l.length) (μ : (I → A) → ℝ) (hμ : founding s μ) (hB : 0 < s.length)
    (hJ : (1-uniformCell A)^ρ.length ≤ uniformCell A)
    (α : ℝ) (ha : 0 < α) (ha' : α < 1) (M : ℝ)
    (hL : ((r++s++z).length:ℝ) ≤ M * Fintype.card A)
    (hH : (l.length:ℝ) + r.length ≤ M * Fintype.card A) :
    let N := (Fintype.card A:ℝ)
    let C := treeMatch σ last ρ (r++s++z) (paths l l' a b c)
    let p := neutralAgreement A (r++s++z).length
    let ν := conditioned (productLaw w) C p
    let η := sweepLaw w s μ
    let roots := fun law => {d : ℝ | 0 < d ∧ mean law (future w (score C) d) = p + α*(1-p)}
    ∃ d e u, IsLeast (roots ν) d ∧ IsLeast (roots η) e ∧ killed (jump w) C 0 (score C) u ∧
      0 < 2 * mean ν u ∧ 0 < 2 * mean η u ∧
      d/e ≤ 108/(α*(1-α)*Real.exp (-2*M)^2) * (s.length/N) ∧
      2 * mean ν u / (2 * mean η u) ≤ 702/(Real.exp (-1)*Real.exp (-2*M)^2) *
        Real.sqrt (M*(s.length*Real.log N^2/N)) := by
  have nh : (2:ℝ) ≤ Fintype.card A := by exact_mod_cast Fintype.one_lt_card
  let pick := paths l l' a b c
  let C := treeMatch σ last ρ (r++s++z) pick
  obtain ⟨⟨d,hd,hd'⟩,h₁,h₂,h₃⟩ := neutral_chromosome w hw hn σ last ρ _ S pick h hp hJ α ha ha'
  obtain ⟨e,he,h₄⟩ := sweep_first w hw hn σ last ρ S r s z h pick hp μ hμ hB α ha ha'
  obtain ⟨u,hu,_⟩ := h₂ 0 le_rfl (score C)
  have h₅ := sweep_chromosome w hw hn σ last ρ S r s z l l' a b c h hl hh μ hμ hB u hu
  have hm := neutral_match w hw σ last ρ _ S pick h hp
  have hpos := reach_positive w hn C u hu _ hm (lt_of_lt_of_le
    (by norm_num) (concordance_range A _).1)
  have hB' : s.length ≤ (r++s++z).length := by simp; omega
  refine ⟨d,e,u,⟨hd,fun x hx => (hd' x hx).ge⟩,he,hu,mul_pos (by norm_num) hpos,
    lt_of_lt_of_le (by positivity) h₅,?_⟩
  exact finite_comparison _ M _ α _ _ d e _ _ nh hB hB' hL hH ha ha'
    (h₁ d hd) h₄ (h₃ u hu) h₅

end SweepTracts
