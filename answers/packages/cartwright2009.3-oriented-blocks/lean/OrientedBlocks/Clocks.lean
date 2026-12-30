module

public import OrientedBlocks.TimeDefs

set_option autoImplicit false

@[expose] public section

noncomputable section
namespace OrientedBlocks
open Finset
open scoped Classical
open Filter Topology

/-- `prop:pulley` Detailed balance makes the likelihood depend on the sum of the branch times. -/
theorem pulley {S : Type} [Countable S] (π : S → ℝ) (K : ℝ → S → S → ℝ)
    (hπ : (∀ x, 0 ≤ π x) ∧ Summable π ∧ (∑' x, π x) = 1)
    (hnonneg : ∀ t : ℝ, 0 ≤ t → ∀ x y, 0 ≤ K t x y)
    (hstoch : ∀ t : ℝ, 0 ≤ t → ∀ x, Summable (K t x) ∧ (∑' y, K t x y) = 1)
    (hrev : ∀ t : ℝ, 0 ≤ t → ∀ x y, π x * K t x y = π y * K t y x)
    (hsem : ∀ t s : ℝ, 0 ≤ t → 0 ≤ s → ∀ x y,
      (∑' a, K t x a * K s a y) = K (t + s) x y)
    {t s : ℝ} (ht : 0 ≤ t) (hs : 0 ≤ s) (x y : S) :
    (∑' a, π a * K t a x * K s a y) = π x * K (t + s) x y := by
  have _ := hπ
  have _ := hnonneg
  have _ := hstoch
  rw [←hsem t s ht hs x y,←tsum_mul_left]
  exact tsum_congr fun a => by rw [hrev t ht a x,mul_assoc]

/-- `prop:clocks` Shared clocks identify the root fraction and the rate ratio. -/
theorem recover_fraction (b : Parameters) (t : Fin 2 → ℝ) (δ «λ» : ℝ)
    (ht : ∀ i, 0 < t i) (hδ : 0 < δ) («hλ» : 0 < «λ») (hclock : clocks b t δ «λ») :
    fraction b = t 0 / (t 0 + t 1) ∧
    ∀ i : Fin 2, Real.log (1 - b.u i) / Real.log (b.p i) = «λ» / δ := by
  have _ := «hλ»
  have hp (i) : Real.log (b.p i) = -δ*t i := by rw [(hclock i).1,Real.log_exp]
  have hu (i) : Real.log (1-b.u i) = -«λ»*t i := by
    rw [(hclock i).2,sub_sub_cancel,Real.log_exp]
  constructor
  · rw [fraction,hp,hp,←mul_add]
    exact mul_div_mul_left _ _ (neg_ne_zero.mpr hδ.ne')
  · intro i
    rw [hu,hp]
    have hi := ht i
    field_simp

/-- `prop:clocks` Branch-specific rates can preserve all block probabilities at every positive placement. -/
theorem free_clocks (b : Parameters) (hb : valid b)
    (t : Fin 2 → ℝ) (ht : ∀ i, 0 < t i) :
    ∃ δ η : Fin 2 → ℝ, (∀ i, 0 < δ i ∧ 0 < η i) ∧ branchClocks b t δ η := by
  refine ⟨fun i => -Real.log (b.p i) / t i,fun i => -Real.log (1-b.u i) / t i,?_,?_⟩
  · intro i
    obtain ⟨hp,hp',hu,hu'⟩ := hb.1 i
    exact ⟨div_pos (neg_pos.mpr (Real.log_neg hp hp')) (ht i),
      div_pos (neg_pos.mpr (Real.log_neg (sub_pos.mpr hu') (by linarith))) (ht i)⟩
  · intro i
    obtain ⟨hp,_,_,hu'⟩ := hb.1 i
    simp [←neg_div,neg_neg,div_mul_cancel₀ _ (ht i).ne',Real.exp_log hp,
      Real.exp_log (sub_pos.mpr hu'),sub_sub_cancel]

theorem same_clocks {b : Parameters} {t t' : Fin 2 → ℝ} {δ η δ' η' : ℝ}
    (ht : ∀ i, 0 < t i) (ht' : ∀ i, 0 < t' i) (hδ : 0 < δ) (hη : 0 < η)
    (hδ' : 0 < δ') (hη' : 0 < η') (h : clocks b t δ η)
    (h' : clocks b t' δ' η') (htime : totalTime t = totalTime t') :
    t = t' ∧ δ = δ' ∧ η = η' := by
  have hf := (recover_fraction b t δ η ht hδ hη h).1.symm.trans
    (recover_fraction b t' δ' η' ht' hδ' hη' h').1
  unfold totalTime at htime
  rw [←htime] at hf
  have h₀ := (div_left_inj₀ (add_pos (ht 0) (ht 1)).ne').mp hf
  have heq : t = t' := by
    funext i
    fin_cases i
    · exact h₀
    · change t 1 = t' 1
      linarith
  subst t'
  have hd := Real.exp_injective ((h 0).1.symm.trans (h' 0).1)
  have hu := Real.exp_injective (sub_right_injective ((h 0).2.symm.trans (h' 0).2))
  exact ⟨rfl,neg_injective (mul_right_cancel₀ (ht 0).ne' hd),
    neg_injective (mul_right_cancel₀ (ht 0).ne' hu)⟩
end OrientedBlocks
