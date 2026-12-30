module

public import CorrelatedToB.Kernel
public import CorrelatedToB.Panel

@[expose] public noncomputable section

namespace CorrelatedToB

open Phylogenetics Phylogenetics.RootedNetwork Phylogenetics.NMSC
open Allman2023 Finset Filter Topology
open scoped Classical
open MeasureTheory

variable {V E X K : Type*} [Fintype V] [Fintype E] [Fintype X] [DecidableEq X]
  [TopologicalSpace K] [CompactSpace K] [MeasurableSpace K] [OpensMeasurableSpace K]
  {N : RootedNetwork V E X} {θ : MetricData E} {r : K → V → ℝ}
  (ν : Measure K) [IsProbabilityMeasure ν]

theorem integrable_kernel (N : RootedNetwork V E X)
    (hc : ∀ v, Continuous (fun k => r k v)) (hr : ∀ k, inRange (r k))
    (θ : MetricData E) (G : Finset (Finset X)) :
    Integrable (fun k => localDist N θ (r k) G) ν := by
  have h := distribution_expansion N hc hr (θ := fun _ : ℝ => θ)
    (fun _ => analyticOnNhd_const) (fun _ => analyticOnNhd_const) G
  exact (expand_continuous h 0).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

/-- `lem:integral` The quartet factors of the mixture are the integrals of its factors. -/
theorem integral_cf (N : RootedNetwork V E X)
    (hc : ∀ v, Continuous (fun k => r k v)) (hr : ∀ k, inRange (r k))
    (θ : MetricData E) (s : QuartetTree X) :
    mixedCF N ν r θ s = ∫ k, localCF N (r k) θ s ∂ν := by
  unfold mixedCF localCF displayCF
  rw [integral_finsetSum]
  · refine sum_congr rfl fun G _ => ?_
    by_cases h : Displays (unroot G) s <;> simp [h,mixedDist]
  intro G _
  by_cases h : Displays (unroot G) s
  · simp only [h, ↓reduceIte]
    exact integrable_kernel ν N hc hr θ G
  simp only [h, ↓reduceIte]
  exact integrable_const _

/-- `lem:integral` A compact latent law satisfies the sufficient properties. -/
theorem integral_family (hN : N.IsPhylogenetic) (hb : N.IsBinary)
    (hc : ∀ v, Continuous (fun k => r k v)) (hr : ∀ k, inRange (r k)) :
    Family N (mixedCF N ν r) := by
  refine ⟨?_,?_,?_⟩
  · intro d s
    have hl (i : E) : AnalyticOnNhd ℝ (fun x : (E → ℝ) × (E → ℝ) => x.1 i) Set.univ :=
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : E => ℝ) i).comp
        (ContinuousLinearMap.fst ℝ (E → ℝ) (E → ℝ))).analyticOnNhd _
    unfold mixedCF displayCF
    refine Finset.analyticOnNhd_fun_sum _ fun G _ => ?_
    by_cases h : Displays (unroot G) s
    · simp only [h, ↓reduceIte,mixedDist]
      exact integrated_expansion ν (distribution_expansion N hc hr
        (θ := fun x : (E → ℝ) × (E → ℝ) => coordMetric N d x.1 x.2)
        hl (analyticOnNhd_coordMetric_inheritance N d) G)
    simp only [h, ↓reduceIte]
    exact analyticOnNhd_const
  · intro θ hθ s hs u hu t ht
    rw [integral_cf ν N hc hr,integral_cf ν N hc hr]
    exact integral_congr_ae (Eventually.of_forall fun k => local_symmetry hN hb hθ (hr k) s hs u hu t ht)
  intro θ hℓ c s hs u hu
  have he (t) : mixedCF N ν r (N.choiceMetric θ c) t = nmscCF N (N.choiceMetric θ c) 0 t := by
    rw [integral_cf ν N hc hr]
    simp_rw [fun k => local_corner N θ (hr k) c]
    simp
  rw [he,he]
  exact (coalescent_family hN 0 ⟨le_rfl,zero_le_one⟩).corner θ hℓ c s hs u hu

/-- `lem:integral` The mixture is normalized and resolves each quartet on its support with positive quartet probabilities. -/
theorem integral_law [Nonempty X] (hN : N.IsPhylogenetic) (hb : N.IsBinary)
    (hθ : N.IsMetric θ) (hc : ∀ v, Continuous (fun k => r k v)) (hr : ∀ k, inRange (r k)) :
    IsDist (mixedDist N ν r θ) ∧ QuartetTests.DisplaysOne (mixedDist N ν r θ) unroot ∧
      ∀ s, 0 < mixedCF N ν r θ s := by
  have hi := integrable_kernel ν N hc hr θ
  refine ⟨⟨fun G => integral_nonneg (fun k => (local_dist hN hb hθ (hr k)).1 G),?_⟩,?_,?_⟩
  · unfold mixedDist
    rw [← integral_finsetSum _ (fun i _ => hi i)]
    simp_rw [fun k => local_total hN hb hθ (hr k)]
    simp
  · intro G hg q hq
    by_contra h
    have hz (k) : localDist N θ (r k) G = 0 := by
      by_contra hn
      exact h (local_unique hN hb hθ (hr k) G hn q hq)
    exact hg (by simp [mixedDist,hz])
  intro s
  rw [integral_cf ν N hc hr]
  have hp (k) := local_full hN hθ (hr k) s
  have hint : Integrable (fun k => localCF N (r k) θ s) ν := by
    unfold localCF displayCF
    refine integrable_finsetSum _ fun G _ => ?_
    by_cases h : Displays (unroot G) s
    · simp only [h, ↓reduceIte]
      exact hi G
    simp only [h, ↓reduceIte]
    exact integrable_const _
  apply (integral_pos_iff_support_of_nonneg (fun k => (hp k).le) hint).mpr
  rw [Function.support_eq_univ (fun k => (hp k).ne'),measure_univ]
  exact zero_lt_one

/-- `thm:latent` Detectability implies consistency under the integrated tree law. -/
theorem integral_consistency (hN : N.IsPhylogenetic) (hb : N.IsBinary)
    (hX : 4 ≤ Fintype.card X) (hθ : N.IsMetric θ)
    (hc : ∀ v, Continuous (fun k => r k v)) (hr : ∀ k, inRange (r k))
    (hd : CFDetectable N (mixedCF N ν r θ)) :
    Consistent N (mixedDist N ν r θ) unroot := by
  have hx : Nonempty X := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨hdist,hu,hp⟩ := integral_law ν hN hb hθ hc hr
  exact iid_consistency hN hX hdist hu hd (fun s _ => hp s)

/-- `thm:latent` The integrated tree law gives consistency for generic parameters. -/
theorem integral_generic (hN : N.IsPhylogenetic) (hb : N.IsBinary)
    (hX : 4 ≤ Fintype.card X) (hc : ∀ v, Continuous (fun k => r k v))
    (hr : ∀ k, inRange (r k)) :
    N.IsGenericNull {θ | N.IsMetric θ ∧ ¬Consistent N (mixedDist N ν r θ) unroot} := by
  refine (generic_detection hN hb _ (integral_family ν hN hb hc hr)).mono ?_
  exact fun _ h => ⟨h.1,fun hd => h.2 (integral_consistency ν hN hb hX h.1 hc hr hd)⟩

/-- `thm:latent` At every positive length vector the integrated law gives consistency for almost all valid inheritance coordinates. -/
theorem integral_fixed (hN : N.IsPhylogenetic) (hb : N.IsBinary)
    (hX : 4 ≤ Fintype.card X) (hc : ∀ v, Continuous (fun k => r k v))
    (hr : ∀ k, inRange (r k)) (ℓ : E → ℝ) (hℓ : ∀ e, 0 < ℓ e) (d : V → E) :
    ∀ᵐ g : E → ℝ, N.IsMetric (coordMetric N d ℓ g) →
      Consistent N (mixedDist N ν r (coordMetric N d ℓ g)) unroot := by
  rw [ae_iff]
  refine measure_mono_null ?_ (fixed_detection hN hb _ (integral_family ν hN hb hc hr) ℓ hℓ d)
  intro g hn
  by_contra h
  exact hn fun hθ => integral_consistency ν hN hb hX hθ hc hr
    (by_contra fun hd => h ⟨hθ,hd⟩)

end CorrelatedToB
