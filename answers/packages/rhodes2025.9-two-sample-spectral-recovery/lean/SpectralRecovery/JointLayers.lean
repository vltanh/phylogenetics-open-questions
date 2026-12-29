module

public import SpectralRecovery.Reading
public import SpectralRecovery.Joint
public import SpectralRecovery.Layers
public import SpectralRecovery.CommonPath
public import SpectralRecovery.Packing

set_option autoImplicit false

@[expose] public section

namespace SpectralRecovery.Packets
noncomputable section
open scoped Classical

open Finset

open MeasureTheory Marked

/-- `lem:telescope` A product of waiting probabilities uses the hazard drops as slopes. -/
theorem waiting_product (a b h : ℝ) (ls : List (ℝ × ℝ)) :
    waits a b h ls = Real.exp (h*a-lastHazard h ls*b) * decays h ls := by
  induction ls generalizing a h with
  | nil =>
    simp only [waits,lastHazard,decays,mul_one]
    congr 1
    ring
  | cons p ls ih =>
    obtain ⟨t,k⟩ := p
    rw [waits,ih,decays,lastHazard,← mul_assoc,← mul_assoc,← Real.exp_add,← Real.exp_add]
    congr 2
    ring

variable {ι J : Type} [Fintype ι] [Fintype J]

private theorem same_reading (R : Reading ι J) {μ ν : Measure (ι → ℝ)} (eq : μ = ν)
    {f g : (J → ℝ) → ℝ} (hx : R.HasDensity μ f) (hy : R.HasDensity ν g) :
    BoxLaw R.lo R.hi f g := by
  intro s hs
  rw [← hx s hs,← hy s hs,eq]

variable {Ω Ψ : Type} [MeasurableSpace Ω] [MeasurableSpace Ψ]

/-- `thm:readout` Equal finite score arrays identify common-route weights from shared prefix readings. -/
theorem sequence_curves
    {R S : Type} [Fintype R] [Fintype S]
    (n : J → ℕ) (hn : ∀ i, 2 ≤ n i) (a b : J → ℝ)
    (x : R → J → ℝ) (c : R → ℝ) (y : S → J → ℝ) (d : S → ℝ)
    (μ : Measure Ω) (ν : Measure Ψ) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (X : ι → Contrast Ω) (Y : ι → Contrast Ψ) (A H : ℕ)
    (hx : Histories A H (scores μ X)) (hy : Histories A H (scores ν Y))
    (obs : Reading ι J)
    (h₁ : obs.HasDensity (contrastLaw μ X) (pathLaw n a b x c))
    (h₂ : obs.HasDensity (contrastLaw ν Y) (pathLaw n a b y d))
    (grid : ∀ k, (∀ i, k i < (2*A)*(2*H)) → scores μ X k = scores ν Y k)
    (u : J → ℝ) (hu : ∀ i, 0 < u i) : coefficient x c u = coefficient y d u := by
  have e : contrastLaw μ X = contrastLaw ν Y :=
    (joint_identification μ ν X Y A H hx hy).mp grid
  exact common_path n hn a b x c y d u hu obs.lo obs.hi obs.nonempty (same_reading obs e h₁ h₂)

variable {E F I : Type} [Fintype E] [Fintype F]

private theorem trials_read {G : Layers E} {T : Layers F} (C : Cover G I)
    (K : ℕ) (L : I → ℕ) (μ ν : Measure (ι → ℝ)) (eq : μ = ν)
    (h : C.Design T K L μ ν) : C.Observed T K L := by
  intro k hk
  obtain ⟨P,fi,ord,B,R,h₁,h₂⟩ := h k hk
  exact ⟨P,fi,ord,B,R.lo,R.hi,R.nonempty,same_reading R eq h₁ h₂⟩

/-- `thm:readout` Equal finite scores for the prescribed packet designs recover the marked transition system. -/
theorem sequence_layers [Fintype I]
    (G : Layers E) (T : Layers F) (C : Cover G I) (D : Cover T J)
    (K : ℕ) (L : I → ℕ) (M : J → ℕ) (hk : 0 < K)
    (bound : (Fintype.card E)^2 + (Fintype.card F)^2 ≤ K)
    (μ : Measure Ω) (ν : Measure Ψ) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (X : ι → Contrast Ω) (Y : ι → Contrast Ψ) (A H : ℕ)
    (hx : Histories A H (scores μ X)) (hy : Histories A H (scores ν Y))
    (h₁ : C.Design T K L (contrastLaw μ X) (contrastLaw ν Y))
    (h₂ : D.Design G K M (contrastLaw ν Y) (contrastLaw μ X))
    (grid : ∀ k, (∀ i, k i < (2*A)*(2*H)) → scores μ X k = scores ν Y k) :
    Exact G T := by
  have e : contrastLaw μ X = contrastLaw ν Y :=
    (joint_identification μ ν X Y A H hx hy).mp grid
  exact recover_layers G T C D K L M hk bound
    (trials_read C K L _ _ e h₁) (trials_read D K M _ _ e.symm h₂)

end
end SpectralRecovery.Packets
