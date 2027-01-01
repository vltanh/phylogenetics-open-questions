module

public import CasterGTR.Averaging

/-! # A common choice of rates for detecting all informative contrasts -/

@[expose] public noncomputable section

open MeasureTheory Phylogenetics Wastral Finset Filter
open Real (exp exp_add exp_pos)

namespace CasterGTR.History

variable {α : Type*} [Fintype α] [DecidableEq α]
  {π : α → ℝ} {Q : Matrix α α ℝ} {b : Module.Basis α ℝ (α → ℝ)} {f : α → ℝ}
  {v : Leaves → ℝ} {r : ℝ}

def residual (f : α → ℝ) (k : Modes α → Fin 3 → α → ℝ)
    (m : Modes α) (o : Leaves) (r T : ℝ) :=
  ∑ i : Fin 3 × α, clockTerm f m (fun q => k m q i.2) i.2 o r T i.1

theorem average_expansion (hm : ∀ i, Repeated.Mode Q (f i) (b i))
    (hf : ∀ i, 0 ≤ f i) (π : α → ℝ) (W : Pattern α → ℝ) (o : Leaves)
    (hv : ∀ i, 0 < v i) (hr : 0 < r) {τ T : ℝ} (hτ : 0 < τ) (hT : 0 < T) :
    average (patternMean π Q W) o v r τ T =
      ∑ m, (coefficients b W m * outside f m o v T * (3:ℝ)⁻¹ *
        residual f (link π b) m o r T) * exp (-slope f m v * τ) := by
  let g := boundary o (tips o v τ T) r T
  let k := link π b
  let A := fun m h a => component f m (fun q => k m q h) h (g a)
  have hi (m h) : Integrable (A m h) trial :=
    int_component f m _ h o v r τ T hf hv hr hτ hT
  have hA (m) : Integrable (fun a => coefficients b W m * ∑ h, A m h a) trial :=
    (integrable_finsetSum _ fun h _ => hi m h).const_mul _
  calc
    _ = ∫ a, ∑ m, coefficients b W m * ∑ h, A m h a ∂trial :=
      integral_congr_ae (ae_of_all _ fun a => pattern_components hm π W (g a))
    _ = _ := by
      rw [integral_finsetSum _ (fun m _ => hA m)]
      refine sum_congr rfl fun m _ => ?_
      rw [integral_const_mul, integral_finsetSum _ (fun h _ => hi m h)]
      have ae (h) : (∫ a, A m h a ∂trial) =
          (3:ℝ)⁻¹ * (pendant f m (tips o v τ T) *
            ∑ q, clockTerm f m (fun q => k m q h) h o r T q) :=
        average_component _ _ _ _ _ _ _ _ _ hf hv hr hτ hT
      simp only [ae, ← mul_sum, pendant_tips, residual, Fintype.sum_prod_type]
      rw [sum_comm (f := fun h q => clockTerm f m (fun q => k m q h) h o r T q)]
      unfold k
      ring

omit [DecidableEq α] in
private theorem extract (m : Modes α) (o : Leaves) (k : Modes α → Fin 3 → α → ℝ)
    (hf : ∀ i, 0 ≤ f i) (hr : 0 < r) (hrg : Regular f k r)
    (hz : ∀ T : ℝ, 0 < T → residual f k m o r T = 0) (x : ℝ) :
    ∑ i : Fin 3 × α, k m i.1 i.2 * exp (-midRate f m o i*x) = 0 := by
  obtain ⟨ha, hw, hb, hreg⟩ := hrg m o
  apply hreg
  have he := recover_resolvent (r*ingRate f m o) (r*f (m o))
    (fun i => r*midRate f m o i)
    (fun i => ∫ ω, eFour f m (fun q => k m q i.2) i.2 o r ω ∂sourcesLaw)
    (fun i => ∫ ω, eThree f m (fun q => k m q i.2) i.2 o r i.1 ω ∂sourcesLaw)
    (fun i => k m i.1 i.2 * rootFactor f m o r) ha hw hb hz
  simp only [mul_div_right_comm, ← sum_mul] at he
  exact (mul_eq_zero.mp he).resolve_right (rootFactor_pos f m o r hf hr).ne'

/-- Zero mean at every collapsed cherry forces zero mean on every resolved
gene tree. Only the species ages and the outgroup vary in the premise. Paper `prop:detect`. -/
theorem detect (hm : ∀ i, Repeated.Mode Q (f i) (b i))
    (hf : ∀ i, 0 ≤ f i) (hs : Function.Injective f)
    (hv : ∀ i, 0 < v i) (hr : 0 < r) (hsep : Function.Injective (fun m => slope f m v))
    (hrg : Regular f (link π b) r) (W : Pattern α → ℝ)
    (hz : ∀ o τ T, 0 < τ → 0 < T → average (patternMean π Q W) o v r τ T = 0) :
    ∀ q s x, 0 < x → patternMean π Q W q s x = 0 := by
  intro q s x hx
  rw [spectral_expansion hm, treeMean]
  apply sum_eq_zero
  intro m _
  by_cases hc : coefficients b W m = 0
  · rw [hc, zero_mul, zero_mul]
  suffices hi : 1 * internal (joint π Q) b m x q = 0 by
    rw [one_mul] at hi
    rw [hi, mul_zero, zero_mul]
  refine resolve_moment hs hx (fun o => ?_) q
  have hmz (T : ℝ) (hT : 0 < T) : residual f (link π b) m o r T = 0 := by
    have he := exp_coefficients (c := fun j => coefficients b W j * outside f j o v T *
      (3:ℝ)⁻¹ * residual f (link π b) j o r T) hsep (fun τ hτ =>
        (average_expansion hm hf π W o hv hr hτ hT).symm.trans (hz o τ T hτ hT)) m
    exact (mul_eq_zero.mp he).resolve_left
      (mul_ne_zero (mul_ne_zero hc (exp_pos _).ne') (by norm_num))
  have he := extract m o (link π b) hf hr hrg hmz x
  rw [Fintype.sum_prod_type] at he
  refine Eq.trans ?_ he
  refine sum_congr rfl fun a _ => ?_
  rw [one_mul, internal_expand hm, mul_sum]
  refine sum_congr rfl fun h _ => ?_
  simp only [singletonFactor, midRate, add_mul, neg_mul, neg_add, exp_add]
  ring

/-- Every nonempty positive interval contains terminal rates separating
the mode assignments. All but finitely many ancestral rates then work
simultaneously for all contrast tables. Paper `prop:detect`. -/
theorem common_rates (hπ : ∀ i, 0 < π i) (hQ : IsRateMatrix Q)
    (hrev : IsReversible π Q) (hs : ¬ RepeatedRate Q)
    {l u : ℝ} (hl : 0 < l) (hu : l < u) :
    ∃ v : Leaves → ℝ, (∀ i, v i ∈ Set.Ioo l u) ∧ ∀ᶠ r in cofinite, 0 < r →
      ∀ W : Pattern α → ℝ,
      (∀ o τ T, 0 < τ → 0 < T → average (patternMean π Q W) o v r τ T = 0) →
      ∀ q s x, 0 < x → patternMean π Q W q s x = 0 := by
  obtain ⟨b,f,hm⟩ := eigenbasis hπ hrev
  have hi : Function.Injective f := by
    by_contra h
    exact hs (repeated_of_collision hm h)
  obtain ⟨v,hv,hsep⟩ := exists_terminal hl hu hi
  refine ⟨v, hv, ?_⟩
  filter_upwards [regular_cofinite f (link π b)] with r hrg
  exact fun hr => detect hm (decay_nonneg hQ hm) hi (fun i => hl.trans (hv i).1) hr hsep hrg

end CasterGTR.History
