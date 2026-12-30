module

public import Discordance.TripletDefs

@[expose] public section

noncomputable section
open scoped BigOperators
open Finset

namespace Discordance.Proof

/-- `thm:stability` Small simultaneous bands approximate the complete observational fiber. -/
theorem confidence_stability {Θ Z : Type*} [TopologicalSpace Θ] [MetricSpace Z]
    (K : Set Θ) (hk : IsCompact K) (P : Θ → Z) (hp : ContinuousOn P K)
    (p : Z) (U : Set Θ) (hu : IsOpen U) (h : {x ∈ K | P x = p} ⊆ U) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ z r, dist p z ≤ r → r ≤ δ →
      {x ∈ K | P x = p} ⊆ {x ∈ K | dist (P x) z ≤ r} ∧
      {x ∈ K | dist (P x) z ≤ r} ⊆ U := by
  have hi : IsCompact (P '' (K \ U)) :=
    (hk.diff hu).image_of_continuousOn (hp.mono (fun _ hx => hx.1))
  have hout : p ∈ (P '' (K \ U))ᶜ := by
    rintro ⟨x, ⟨hx, hn⟩, he⟩
    exact hn (h ⟨hx, he⟩)
  obtain ⟨ε, he, hb⟩ := Metric.isOpen_iff.mp hi.isClosed.isOpen_compl p hout
  refine ⟨ε/3, by positivity, fun z r hz hr => ⟨?_, ?_⟩⟩
  · rintro x ⟨hx, hx'⟩
    exact ⟨hx, by rw [hx']; exact hz⟩
  · rintro x ⟨hx, hx'⟩
    by_contra hn
    have hdist := dist_triangle_right (P x) p z
    have hm : P x ∈ Metric.ball p ε := Metric.mem_ball.mpr (by linarith)
    exact hb hm ⟨x, ⟨hx, hn⟩, rfl⟩

/-- `thm:stability` The switching triplet gives a continuous panel on positive stopping rates. -/
theorem triplet_continuity {I : Type*} (s : I → ℝ) (hs : ∀ i, 0 < s i)
    (K : Set (Fin 5 → ℝ)) (hk : ∀ x ∈ K, 0 < x 0 ∧ 0 ≤ x 1 ∧ 0 ≤ x 2) :
    ContinuousOn (fun x : Fin 5 → ℝ => fun i => tripletCurve (x 0) (x 1) (x 2) (x 3) (x 4) (s i))
      K := by
  apply continuousOn_pi.mpr
  intro i
  unfold tripletCurve
  refine ContinuousOn.add (by fun_prop) (ContinuousOn.div (by fun_prop) (by fun_prop) ?_)
  intro x hx
  obtain ⟨hc, ha, hb⟩ := hk x hx
  have := hs i
  positivity

end Discordance.Proof
