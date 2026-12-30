module

public import LocusQuartets.Votes

@[expose] public noncomputable section

namespace LocusQuartets

open Filter Topology MeasureTheory

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

theorem agree_limit {A B : ℕ → Set Ω} {c : ℝ}
    (ha : ∀ n, MeasurableSet (A n)) (hb : ∀ n, MeasurableSet (B n))
    (h : ∀ᵐ ω ∂μ, ∀ᶠ n in atTop, ω ∈ A n ↔ ω ∈ B n)
    (hl : Tendsto (fun n => μ.real (B n)) atTop (𝓝 c)) :
    Tendsto (fun n => μ.real (A n)) atTop (𝓝 c) := by
  let E (n : ℕ) := {ω | ω ∈ A n ↔ ω ∈ B n}
  have he (n : ℕ) : MeasurableSet (E n) := by
    rw [show E n = (A n ∩ B n) ∪ ((A n)ᶜ ∩ (B n)ᶜ) by ext; simp [E]; tauto]
    exact ((ha n).inter (hb n)).union ((ha n).compl.inter (hb n).compl)
  have hc : Tendsto (fun n => μ.real (E n)ᶜ) atTop (𝓝 0) := by
    have ht := (tendsto_const_nhds (x := (1:ℝ))).sub (probability_limit he h)
    simpa [measureReal_compl (he _)] using ht
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le (by simpa only [sub_zero] using hl.sub hc)
    (by simpa only [add_zero] using hl.add hc)
  · intro n
    have hsub : B n ⊆ A n ∪ (E n)ᶜ := fun ω hw =>
      or_iff_not_imp_right.mpr fun h' => (not_not.mp h').mpr hw
    exact sub_le_iff_le_add.mpr ((measureReal_mono hsub).trans (measureReal_union_le _ _))
  · intro n
    have hsub : A n ⊆ B n ∪ (E n)ᶜ := fun ω hw =>
      or_iff_not_imp_right.mpr fun h' => (not_not.mp h').mp hw
    exact (measureReal_mono hsub).trans (measureReal_union_le _ _)

namespace Six

variable {B T : Tree} {W : ℕ → Ω → Weights Taxon} {b : Frame Taxon → Family} {z J : ℝ}

/-- Limiting probability of being the unique maximizer. -/
def Half (μ : Measure Ω) (W : ℕ → Ω → Weights Taxon) (B : Tree) :=
  Tendsto (fun n => μ.real {ω | Wins (fun U => U = B) (scores W ω n)}) atTop (𝓝 (1/2))

theorem winner_iff (L : Tree → ℝ) (h : T ≠ B) (ho : ∀ U, U ≠ B → U ≠ T → L U < L B) :
    (Wins (fun U => U = B) L ↔ L T < L B) ∧ (Wins (fun U => U = T) L ↔ L B < L T) := by
  constructor
  · constructor
    · intro he
      by_contra! hle
      apply h
      apply he
      intro U
      by_cases e : U = B
      · exact e ▸ hle
      by_cases g : U = T
      · exact (congrArg L g).le
      exact (ho _ e g).le.trans hle
    · intro hl U hu
      by_contra hne
      by_cases he : U = T
      · exact (not_lt.mpr (hu B)) (he ▸ hl)
      exact (not_lt.mpr (hu B)) (ho _ hne he)
  · constructor
    · intro he
      by_contra! hle
      apply h.symm
      apply he
      intro U
      by_cases e : U = B
      · exact (congrArg L e).le
      by_cases g : U = T
      · exact g ▸ hle
      exact (ho _ e g).le
    · intro hl U hu
      by_contra hne
      by_cases he : U = B
      · exact (not_lt.mpr (hu T)) (he ▸ hl)
      exact (not_lt.mpr (hu T)) ((ho _ he hne).trans hl)

/-- All optimizers at a crossing lie on the two leading resolutions
eventually almost surely. Each is uniquely optimal with limiting
probability one half. -/
theorem Marginals.boundary (h : Marginals μ W B b z) (hz : 0 ≤ z) (hs : z ≤ 1/32)
    (hc : comparisons B T 0 J (fun f => (b f).mean z)) (hj : 0 < J)
    (hb : TrueTree B) (ht : FalseTree T) (hi : Joint μ W B T) :
    Selects μ W (fun U => U = B ∨ U = T) ∧ Half μ W B ∧ Half μ W T := by
  have hl := h.leading hz hs hc hj hb ht
  have he := distinct_trees hb ht
  have hh : ∀ᵐ ω ∂μ, ∀ᶠ n in atTop, Wins (fun U => U = B ∨ U = T) (scores W ω n) := by
    filter_upwards [hl] with ω hω
    filter_upwards [hω] with n hn
    intro U hu
    by_contra! hne
    exact (not_lt.mpr (hu B)) (hn U hne.1 hne.2)
  obtain ⟨h₂,h₀⟩ := h.tie hz hs hc ht
  obtain ⟨hpos,hneg⟩ := balanced_sign h₂ hi.1 hi.2.1 h₀ (hi.nonzero he)
  have hm (n : ℕ) : Measurable fun ω => sampleMean (vote W B T) ω n := by
    simp only [sampleMean,vote,difference,Frame.weight]
    exact (Finset.measurable_fun_sum _ fun _ _ => Finset.measurable_fun_sum _
      fun _ _ => (h.1 _ _ _).sub (h.1 _ _ _)).div_const _
  refine ⟨⟨hh,probability_limit (measurable_wins h.1) hh⟩,?_,?_⟩
  · apply agree_limit (measurable_wins h.1)
      (fun n => measurableSet_lt measurable_const (hm n)) _ hpos
    filter_upwards [hl] with ω hω
    filter_upwards [hω] with n hn
    exact (winner_iff _ he hn).1.trans (by rw [← sub_pos,vote_mean]; simp)
  · apply agree_limit (measurable_wins h.1)
      (fun n => measurableSet_lt (hm n) measurable_const) _ hneg
    filter_upwards [hl] with ω hω
    filter_upwards [hω] with n hn
    exact (winner_iff _ he hn).2.trans (by
      rw [← sub_neg,vote_mean]
      change 2 * _ < 0 ↔ sampleMean (vote W B T) ω n < 0
      constructor <;> intro h₁ <;> linarith)

end Six

end LocusQuartets
