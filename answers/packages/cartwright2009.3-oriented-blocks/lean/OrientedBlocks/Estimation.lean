module

public import OrientedBlocks.Continuity
public import OrientedBlocks.Fit
public import OrientedBlocks.Calibrate

set_option autoImplicit false

@[expose] public section

noncomputable section
namespace OrientedBlocks
open Finset
open scoped Classical
open Filter Topology

/-- `thm:estimation` Finite minimum-distance fits exist and converge under coordinatewise frequency convergence. -/
theorem compact_estimation {σ Θ : Type} [Fintype σ] [TopologicalSpace Θ] [CompactSpace Θ]
    (count : Mass) (hc : probabilityMass count) (hcount : ∃ n > 0, 0 < count n)
    (b : Θ → Parameters) (e : Θ → Emissions σ) (hb : ∀ t, valid (b t))
    (he : ∀ t, validEmissions (e t)) (hi : ∀ t, informative (e t))
    (h : continuousData b e) (hj : ∀ s t, b s = b t → e s = e t → s = t)
    (θ : Θ) (E : ℕ → WordPair σ → ℝ) (he' : ∀ n x, 0 ≤ E n x) (hm : ∀ n, HasSum (E n) 1)
    (hE : ∀ x, Tendsto (fun n => E n x) atTop (𝓝 (sequenceLaw count b e θ x)))
    (S : ℕ → Finset (WordPair σ)) (hS : ∀ n, (S n).Nonempty)
    (hT : ∀ x, ∀ᶠ n in atTop, x ∈ S n) :
    (∃ a, minimizes (sequenceLaw count b e) E S hS a) ∧
    ∀ a, minimizes (sequenceLaw count b e) E S hS a → Tendsto a atTop (𝓝 θ) := by
  have hL := continuous_likelihood hc hb he h
  have hinj : Function.Injective (sequenceLaw count b e) := by
    intro s t hst
    obtain ⟨h₁,h₂⟩ := full_identification count hc hcount (b s) (b t) (hb s) (hb t)
      (e s) (e t) (he s) (he t) (hi s) hst
    exact hj s t h₁ h₂
  have hz : (0:ℝ) ∈ Set.Icc 0 1 := by simp
  exact ⟨finite_minimizer hL θ E S hS,fun _ ha => consistent_minimizer hL hinj
    (θ := θ) (length_sum hc (hb θ) (he θ) hz hz).1 (likelihood_prob hc (hb θ) (he θ))
    he' hm hE hS hT ha⟩
end OrientedBlocks
