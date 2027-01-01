module

public import CasterGTR.TreeBridge

/-! # Recovery and failure for the explicit observed sample -/

@[expose] public noncomputable section

namespace CasterGTRStatement.Comparison

open CasterGTRStatement TreeModel Filter Finset MeasureTheory Topology

variable {α : Type*} [Fintype α] [DecidableEq α] [MeasurableSpace α] [MeasurableSingletonClass α]
  {π : α → ℝ} {Q : Matrix α α ℝ}

section Trees

variable {X Ω : Type*} [Fintype X] [DecidableEq X] [MeasurableSpace Ω]
  {σ : SpeciesTree X} {ν : Measure Ω} {ρ : Ω → MSCRateField X}

omit [MeasurableSingletonClass α] in
theorem one_law (σ : SpeciesTree X) (hρ : IsRateLaw ν ρ)
    (hπ : ∀ i, 0 < π i) (hn : ∑ i, π i = 1)
    (hq : ∀ i j, i ≠ j → 0 ≤ Q i j) (hz : ∀ i, ∑ j, Q i j = 0)
    (hr : ∀ i j, π i * Q i j = π j * Q j i) :
    IsProbabilityMeasure (geneLaw σ ν ρ π Q) := by
  rw [geneLaw_eq]
  exact CasterGTR.Repeated.geneLaw_probability (rates hρ) hπ hn ⟨hq,hz⟩ hr

theorem single_recovery (hσ : σ.IsBinary) (hρ : IsRateLaw ν ρ)
    (hπ : ∀ i, 0 < π i) (hn : ∑ i, π i = 1)
    (hq : ∀ i j, i ≠ j → 0 ≤ Q i j) (hz : ∀ i, ∑ j, Q i j = 0)
    (hr : ∀ i j, π i * Q i j = π j * Q j i)
    {k : ℝ} {f g : α → ℝ} (hf : Mode Q k f) (hg : Mode Q k g) (hi : Visible Q f g) :
    ∀ᵐ z ∂Measure.infinitePi (fun _ : ℕ => geneLaw σ ν ρ π Q), ∀ᶠ n in atTop,
      IsUniqueMax (fun T => ∑ i ∈ range n,
        quartetSupport (fun q => quartetWeight (weight f g) q (z i).2) T)
        (unroot σ.clusters) := by
  simp_rw [geneLaw_eq]
  exact CasterGTR.Repeated.consistent (isBinary_toLibSpeciesTree hσ) (rates hρ)
    hπ hn ⟨hq,hz⟩ hr hf hg hi

omit [MeasurableSingletonClass α] in
theorem paired_law (σ : SpeciesTree X) (hρ : IsRateLaw ν ρ)
    {p : Ω → α → ℝ} {A : Ω → Matrix α α ℝ}
    (hp : ∀ ω i, 0 < p ω i) (hn : ∀ ω, ∑ i, p ω i = 1)
    (hq : ∀ ω i j, i ≠ j → 0 ≤ A ω i j) (hz : ∀ ω i, ∑ j, A ω i j = 0)
    (hr : ∀ ω i j, p ω i * A ω i j = p ω j * A ω j i)
    (hpm : ∀ i, Measurable fun ω => p ω i) (hm : ∀ i j, Measurable fun ω => A ω i j) :
    IsProbabilityMeasure (pairLaw σ ν ρ p A) := by
  rw [pairLaw_eq]
  exact CasterGTR.pairLaw_probability (rates hρ) hp hn (fun ω => ⟨hq ω,hz ω⟩) hr hpm hm

theorem paired_recovery (hσ : σ.IsBinary) (hρ : IsRateLaw ν ρ)
    {p : Ω → α → ℝ} {A : Ω → Matrix α α ℝ}
    (hp : ∀ ω i, 0 < p ω i) (hn : ∀ ω, ∑ i, p ω i = 1)
    (hq : ∀ ω i j, i ≠ j → 0 ≤ A ω i j) (hz : ∀ ω i, ∑ j, A ω i j = 0)
    (hr : ∀ ω i j, p ω i * A ω i j = p ω j * A ω j i)
    (ha : ∀ ω, ∃ i j, i ≠ j ∧ 0 < A ω i j)
    (hpm : ∀ i, Measurable fun ω => p ω i) (hm : ∀ i j, Measurable fun ω => A ω i j) :
    ∀ᵐ z ∂Measure.infinitePi (fun _ : ℕ => pairLaw σ ν ρ p A), ∀ᶠ n in atTop,
      IsUniqueMax (fun T => ∑ i ∈ range n, quartetSupport
        (fun q => quartetWeight (matchWeight (p (z i).1.2)) q (z i).2) T)
        (unroot σ.clusters) := by
  simp_rw [pairLaw_eq]
  exact CasterGTR.pair_consistent (isBinary_toLibSpeciesTree hσ) (rates hρ)
    hp hn (fun ω => ⟨hq ω,hz ω⟩) hr ha hpm hm

theorem frequency_recovery (hσ : σ.IsBinary) (hρ : IsRateLaw ν ρ)
    (hπ : ∀ i, 0 < π i) (hn : ∑ i, π i = 1) {A : Ω → Matrix α α ℝ}
    (hq : ∀ ω i j, i ≠ j → 0 ≤ A ω i j) (hz : ∀ ω i, ∑ j, A ω i j = 0)
    (hr : ∀ ω i j, π i * A ω i j = π j * A ω j i)
    (ha : ∀ ω, ∃ i j, i ≠ j ∧ 0 < A ω i j)
    (hm : ∀ i j, Measurable fun ω => A ω i j) (a : X) :
    ∀ᵐ z ∂Measure.infinitePi (fun _ : ℕ => pairLaw σ ν ρ (fun _ => π) A), ∀ᶠ n in atTop,
      IsUniqueMax (fun T => ∑ i ∈ range n, quartetSupport
        (fun q => quartetWeight (matchWeight (firstFrequency a (fun k => (z k).2) n)) q (z i).2) T)
        (unroot σ.clusters) := by
  simp_rw [pairLaw_eq]
  exact CasterGTR.pair_consistent_empirical (isBinary_toLibSpeciesTree hσ)
    (rates hρ) hπ hn (fun ω => ⟨hq ω,hz ω⟩) hr ha hm a

theorem fitted_recovery (hσ : σ.IsBinary) (hρ : IsRateLaw ν ρ)
    {m : Finset X → MeasurableSpace Ω} (hind : Independent ν ρ m)
    (hπ : ∀ i, 0 < π i) (hn : ∑ i, π i = 1)
    (hq : ∀ i j, i ≠ j → 0 ≤ Q i j) (hz : ∀ i, ∑ j, Q i j = 0)
    (hr : ∀ i j, π i * Q i j = π j * Q j i) (hne : Q ≠ 0) (r : X) :
    ∀ᵐ z ∂Measure.infinitePi (fun _ : ℕ => geneLaw σ ν ρ π Q), ∀ᶠ n in atTop,
      IsUniqueMax (fun T => ∑ i ∈ range n,
        quartetSupport (fit (site (fun k => (z k).2) n r (z i).2)) T)
        (unroot σ.clusters) := by
  simp_rw [geneLaw_eq]
  exact CasterGTR.Calibration.Mixed.consistent (isBinary_toLibSpeciesTree hσ)
    (rates hρ) (independent hind) hπ hn ⟨hq,hz⟩ hr hne r

end Trees

theorem fitted_reversal (hπ : ∀ i, 0 < π i) (hn : ∑ i, π i = 1)
    (hq : ∀ i j, i ≠ j → 0 ≤ Q i j) (hz : ∀ i, ∑ j, Q i j = 0)
    (hr : ∀ i j, π i * Q i j = π j * Q j i) (hne : Q ≠ 0)
    {L H u g₀ g₁ : ℝ} (hLH : 0 < L ∧ L < H) (hu : 0 < u) (hg₀ : 0 < g₀) (hg : g₀ < g₁) :
    ∀ᶠ δ in 𝓝[>] (0:ℝ), ∀ hδ : 0 < δ,
      (balanced hδ).IsBinary ∧ other ≠ unroot (balanced hδ).clusters ∧
      ∀ᵐ z ∂Measure.infinitePi (fun _ : ℕ =>
        geneLaw (balanced hδ) coin (shared L H u g₀ g₁) π Q),
      ∀ᶠ n in atTop, ∀ r : Fin 4,
        IsUniqueMax (fun T => ∑ i ∈ range n,
          quartetSupport (fit (site (fun k => (z k).2) n r (z i).2)) T) other := by
  simp_rw [geneLaw_eq]
  exact CasterGTR.Multiplier.wrong_tree (Q := Q) hπ hn ⟨hq,hz⟩ hr hne hLH hu hg₀ hg

end CasterGTRStatement.Comparison
