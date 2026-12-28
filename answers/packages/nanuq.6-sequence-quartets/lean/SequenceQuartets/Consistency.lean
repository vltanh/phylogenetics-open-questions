module

public import SequenceQuartets.Calibration

@[expose] public section

open Filter Finset
open scoped BigOperators Classical Topology
noncomputable section

namespace SequenceQuartets

open Phylogenetics Phylogenetics.RootedNetwork Phylogenetics.NMSC
open PhyloNetwork PhyloNetwork.Level1 Nanuq

variable {V E X : Type*} [Fintype V] [Fintype E] [Fintype X] [DecidableEq X]
variable {N : RootedNetwork V E X}

variable {J : Type*}

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

variable {Ω I : Type*} [MeasurableSpace Ω] [Fintype I]
variable {P : Measure Ω} [IsProbabilityMeasure P]
variable {Y : I → Ω → X → X → J → ℝ} {w : I → ℝ} {F : X → X → J → ℝ} {p : J}

variable {r : ℕ → ℝ}

private theorem small_one {f g k : J → ℝ} (h : One (some 0) f g k)
    (hr : Tendsto r atTop (𝓝 0)) : ∀ᶠ n in atTop, One (some (r n)) f g k := by
  obtain ⟨i, hi⟩ := h.2 0 rfl
  filter_upwards [(hr.const_mul 4).eventually_lt_const hi] with n hn
  refine ⟨h.1, fun x hx => ?_⟩
  have he : r n = x := Option.some.inj hx
  exact ⟨i, he ▸ hn⟩

private theorem small_two {f g k : J → ℝ} (h : Two (some 0) p f g k)
    (hr : Tendsto r atTop (𝓝 0)) : ∀ᶠ n in atTop, Two (some (r n)) p f g k := by
  obtain ⟨ha, hb, i, hi⟩ := h.2.2 0 rfl
  have hm := (hr.const_mul 4).const_add (f p)
  filter_upwards [hm.eventually_lt_const ha, hm.eventually_lt_const hb,
    (hr.const_mul 4).eventually_lt_const hi] with n hx hy hn
  refine ⟨h.1, h.2.1, fun x h => ?_⟩
  have he : r n = x := Option.some.inj h
  exact he ▸ ⟨hx, hy, i, hn⟩

omit [Fintype X] in
private theorem small_profile {U W Z : Prop} {f g k : J → ℝ}
    (h : Profile (One (some 0)) (Two (some 0) p) U W Z f g k)
    (hr : Tendsto r atTop (𝓝 0)) :
    ∀ᶠ n in atTop, Profile (One (some (r n))) (Two (some (r n)) p) U W Z f g k := by
  rcases h with ⟨h₁,h₂,h₃,h⟩ | ⟨h₁,h₂,h₃,h⟩ | ⟨h₁,h₂,h₃,h⟩ |
    ⟨h₁,h₂,h₃,h⟩ | ⟨h₁,h₂,h₃,h⟩ | ⟨h₁,h₂,h₃,h⟩
  · exact (small_one h hr).mono fun _ hg => Or.inl ⟨h₁,h₂,h₃,hg⟩
  · exact (small_one h hr).mono fun _ hg => Or.inr (Or.inl ⟨h₁,h₂,h₃,hg⟩)
  · exact (small_one h hr).mono fun _ hg => Or.inr (Or.inr (Or.inl ⟨h₁,h₂,h₃,hg⟩))
  · exact (small_two h hr).mono fun _ hg => Or.inr (Or.inr (Or.inr (Or.inl ⟨h₁,h₂,h₃,hg⟩)))
  · exact (small_two h hr).mono fun _ hg => Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h₁,h₂,h₃,hg⟩))))
  · exact (small_two h hr).mono fun _ hg => Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨h₁,h₂,h₃,hg⟩))))

omit [Fintype V] [Fintype E] in
theorem eventual_margin (h : Model N F p (some 0)) (hr : Tendsto r atTop (𝓝 0)) :
    ∀ᶠ n in atTop, Model N F p (some (r n)) := by
  unfold Model Fits
  rw [eventually_all]
  intro a
  rw [eventually_all]
  intro b
  rw [eventually_all]
  intro c
  rw [eventually_all]
  intro hab
  rw [eventually_all]
  intro hac
  rw [eventually_all]
  intro hbc
  exact small_profile (h a b c hab hac hbc) hr

variable [Fintype J] {K : ℕ → Type*} [∀ n, Fintype (K n)] {u : ∀ n, K n → ℝ}

omit [DecidableEq X] in
theorem shrinking_risk (X J : Type*) [Fintype X] [Fintype J]
    (hv : ∀ n, 0 < scale (u n)) (hu : Tendsto (fun n => scale (u n)) atTop (𝓝 0)) :
    Tendsto (fun n => shrinking (u n)) atTop (𝓝 0) ∧
    Tendsto (fun n => risk X J (u n) (shrinking (u n))) atTop (𝓝 0) := by
  have hs : Tendsto (fun n => Real.sqrt (scale (u n))) atTop (𝓝 0) := by simpa using hu.sqrt
  refine ⟨by simpa [shrinking] using hs.sqrt, ?_⟩
  have hs' : Tendsto (fun n => Real.sqrt (scale (u n))) atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨hs, Eventually.of_forall fun n => Real.sqrt_pos.mpr (hv n)⟩
  have he (n : ℕ) : -2 * (shrinking (u n))^2 / scale (u n) = -2 * (Real.sqrt (scale (u n)))⁻¹ := by
    have hp := hv n
    have hp' := Real.sqrt_pos.mpr hp
    rw [shrinking, Real.sq_sqrt hp'.le]
    field_simp
    nlinarith [Real.sq_sqrt hp.le]
  have hlim := Real.tendsto_exp_atBot.comp
    (hs'.inv_tendsto_nhdsGT_zero.const_mul_atTop_of_neg (show (-2 : ℝ) < 0 by norm_num))
  simp only [risk, he]
  simpa only [Function.comp_def, Pi.inv_apply, mul_zero] using
    hlim.const_mul (2 * (Fintype.card X : ℝ)^2 * Fintype.card J)

/-- The sampling spaces and weight vectors may vary with the alignment. -/
theorem consistent (hN : N.IsPhylogenetic) (hBin : N.IsBinary) (hLevel : N.IsLevelOne)
    (hX : 4 ≤ Fintype.card X) (h : Model N F p (some 0))
    {B : ℕ → Type*} [∀ n, MeasurableSpace (B n)]
    (μ : ∀ n, Measure (B n)) [∀ n, IsProbabilityMeasure (μ n)]
    (Z : ∀ n, K n → B n → X → X → J → ℝ)
    (sample : ∀ n, Sampling (μ n) (u n) (Z n) F)
    (hu : Tendsto (fun n => scale (u n)) atTop (𝓝 0)) :
    Tendsto (fun n => (μ n).real {z |
      ¬ Recovered hN hX (inference p (shrinking (u n)) (estimate (u n) (Z n) z))})
        atTop (𝓝 0) := by
  obtain ⟨hr, hlim⟩ := shrinking_risk X J (fun n => scale_positive (sample n)) hu
  refine squeeze_zero' (Eventually.of_forall fun _ => measureReal_nonneg) ?_ hlim
  exact (eventual_margin h hr).mono fun n hn =>
    recovery hN hBin hLevel hX _ (Real.sqrt_nonneg _) hn (sample n)

end SequenceQuartets
