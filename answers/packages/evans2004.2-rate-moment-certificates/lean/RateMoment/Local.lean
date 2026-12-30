module

public import RateMoment.Adjustment
public import RateMoment.Tripod

@[expose] public section

noncomputable section
open scoped Classical BigOperators

namespace RateMoment

open Filter Topology

/-- `thm:transform` Nearby transform arguments can be matched while preserving moments. -/
theorem transform_neighborhood {J : Type} [Fintype J] [DecidableEq J] (d : ℕ)
    {M : ℝ} (hM : 1 < M) (u : J → ℝ) (hu : ∀ j, 0 < u j) (hi : Function.Injective u) :
    ∃ μ : RateLaw (Axes (d+1) J → Bool), Positive μ ∧ secondMoment μ < M ∧
      (∀ b, 0 < μ.weight b) ∧ ∀ᶠ v in 𝓝 u,
        ∃ ν : RateLaw (Axes (d+1) J → Bool), Positive ν ∧ secondMoment ν < M ∧
          (∀ b, 0 < ν.weight b) ∧ μ.rate = ν.rate ∧
          sameMoments d μ.weight μ.rate ν.weight ν.rate ∧
          ∀ i, correlation μ (u i) = correlation ν (v i) := by
  obtain ⟨δ,hδ,hu',hδM⟩ := grid_width hM
  obtain ⟨μ,hw,hr,hp,hm⟩ := grid_law hδ hu' hδM (flat (I := Axes (d+1) J))
    flat_positive (flat_total _) (flat_mean _ _)
  refine ⟨μ,hp,hm,by rw [hw]; exact flat_positive,?_⟩
  filter_upwards [nearby_positive (d+1) hδ u hu hi] with v hv
  obtain ⟨ν,hv',hs,hq,hn⟩ := adjusted_law (d+1) (by omega) hδ hu' hδM u v hv.2
  refine ⟨ν,hq,hn,by rw [hv']; exact hv.2,hr.trans hs.symm,?_,?_⟩
  · rw [hw,hr,hv',hs]
    exact fun k hk => adjusted_moment (d+1) δ u v _ (by omega)
  · intro i
    change laplace μ.weight μ.rate _ = laplace ν.weight ν.rate _
    rw [hw,hr,hv',hs]
    exact (adjusted_transform _ hδ u v hv.1 i).symm

theorem nodes_positive {u : ℝ} (hu : 2 < u) : ∀ j, 0 < nodes u j := by
  intro j
  fin_cases j <;> simp [nodes] <;> linarith

theorem nodes_injective {u : ℝ} (hu : 2 < u) (he : u ≠ 4) : Function.Injective (nodes u) := by
  intro i j
  fin_cases i <;> fin_cases j <;> simp [nodes] <;> intro h <;> exfalso <;> apply he <;> linarith

theorem nodes_continuous : Continuous nodes := by
  apply continuous_pi
  intro i
  fin_cases i <;> simp [nodes] <;> fun_prop

/-- `thm:local` The full table stays fixed along an interval of edges. -/
theorem tripod_neighborhood (d : ℕ) {M u : ℝ} (hM : 1 < M) (hu : 2 < u) (he : u ≠ 4) :
    ∃ μ : RateLaw (Axes (d+1) (Fin 4) → Bool), Positive μ ∧ secondMoment μ < M ∧
      (∀ b, 0 < μ.weight b) ∧ ∀ᶠ t in 𝓝 u, 2 < t ∧
        ∃ ν : RateLaw (Axes (d+1) (Fin 4) → Bool), Positive ν ∧ secondMoment ν < M ∧
          (∀ b, 0 < ν.weight b) ∧ μ.rate = ν.rate ∧
          sameMoments d μ.weight μ.rate ν.weight ν.rate ∧
          tripod μ.weight μ.rate u = tripod ν.weight ν.rate t := by
  obtain ⟨μ,hp,hm,hw,h⟩ := transform_neighborhood d hM _ (nodes_positive hu) (nodes_injective hu he)
  refine ⟨μ,hp,hm,hw,?_⟩
  filter_upwards [nodes_continuous.continuousAt.eventually h, lt_mem_nhds hu] with t ht ht'
  obtain ⟨ν,hq,hn,hv,hr,hd,hf⟩ := ht
  exact ⟨ht',ν,hq,hn,hv,hr,hd,(tripod_iff _ _ _ _ _ _ μ.total ν.total).mpr hf⟩

theorem positive_supported {ι : Type*} [Fintype ι] (μ : RateLaw ι) (hp : Positive μ) :
    supported μ.weight μ.rate := ⟨μ.weight_nonneg,μ.total,hp⟩

/-- `thm:clock` Characterization of universal edge recovery with a cap. -/
theorem clock_identified_iff (d : ℕ) {M u : ℝ} (hM : 1 ≤ M) (hu : 2 < u) :
    clockIdentified d M u ↔ M = 1 ∨ u = 4 := by
  constructor
  · intro h
    by_contra! hbad
    obtain ⟨μ,hp,hm,_,hh⟩ := tripod_neighborhood d (hM.lt_of_ne (Ne.symm hbad.1)) hu hbad.2
    obtain ⟨ε,hε,hnear⟩ := Metric.eventually_nhds_iff.mp hh
    have hdist : dist (u+ε/2) u < ε := by
      rw [Real.dist_eq, add_sub_cancel_left, abs_of_pos (by positivity)]
      linarith
    obtain ⟨ht,ν,hq,hn,_,_,hd,hf⟩ := hnear hdist
    have := h μ ν _ hp hq hm.le hn.le ht hd hf
    linarith
  · intro hor ι κ _ _ μ ν t hp hq hm hn ht _ hf
    rcases hor with rfl | rfl
    · have he : correlation μ u = correlation ν t :=
        (tripod_iff _ _ _ _ _ _ μ.total ν.total).mp hf 1
      have hu' : correlation μ u = Real.exp (-u) :=
        le_antisymm (by simpa [upperEnvelope] using
          correlation_upper μ (le_refl 1) hm (by linarith : 0 ≤ u)) (correlation_lower μ _)
      have ht' : correlation ν t = Real.exp (-t) :=
        le_antisymm (by simpa [upperEnvelope] using
          correlation_upper ν (le_refl 1) hn (by linarith : 0 ≤ t)) (correlation_lower ν _)
      rw [hu',ht'] at he
      exact neg_injective (Real.exp_injective he)
    · exact ((clock_comparison _ _ _ _ _ _ (positive_supported μ hp)
        (positive_supported ν hq) hf).2.1.mp rfl).symm

end RateMoment
