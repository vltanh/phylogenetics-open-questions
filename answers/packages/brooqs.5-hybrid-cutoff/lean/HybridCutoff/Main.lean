module

public import HybridCutoff.Rate
public import HybridCutoff.Pooling
public import HybridCutoff.TripletSample

set_option autoImplicit false

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory Filter
open scoped Topology

namespace HybridCutoff

/-- `lem:route` The first support point in a finite positive mixture. -/
theorem route_cutoff {J : Type*} [Fintype J] (F : J → ℝ → ℝ) (weight age : J → ℝ)
    (j₀ : J) (hw : ∀ j, 0 < weight j) (hmin : ∀ j, age j₀ ≤ age j)
    (hbelow : ∀ j a, a < age j → F j a = 0)
    (habove : ∀ j a, age j < a → 0 < F j a)
    (hnonneg : ∀ j a, 0 ≤ F j a) :
    (∀ a < age j₀, ∑ j, weight j * F j a = 0) ∧
    (∀ a > age j₀, 0 < ∑ j, weight j * F j a) := by
  exact HybridCutoffProof.route_cutoff F weight age j₀ hw hmin hbelow habove hnonneg

/-- `thm:decode` Exact orientation of a cycle of known order. -/
theorem exact_decode {d : ℕ} (C : Cycle d) (hC : Valid C) :
    decode (cycleOrder C) (cutoff C) 0 = some (C.hybrid, C.rootSide) := by
  exact HybridCutoffProof.exact_decode C hC

/-- `thm:decode` Stability of the extremal graphs. -/
theorem tolerant_decode {d : ℕ} (C : Cycle d) (hC : Valid C)
    (est : Pair d → ℝ) (r ε ζ Δ : ℝ) (hr : 0 < r) (hε : 0 ≤ ε) (hζ : 0 ≤ ζ)
    (hg : SeparatedValues (fun e => r * cutoff C e) Δ) (hgap : 2*(ε+2*ζ) < Δ)
    (hest : ∀ e, r*cutoff C e - ζ ≤ est e ∧ est e ≤ r*cutoff C e + ε + ζ) :
    decode (cycleOrder C) est (ε+2*ζ) = some (C.hybrid, C.rootSide) := by
  exact HybridCutoffProof.tolerant_decode C hC est r ε ζ Δ hr hε hζ hg hgap hest

/-- `thm:ratios` Rate cancellation for times with an exponential moment. -/
theorem rate_ratio_identifiability {d : ℕ} {Ω Ω' : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Ω']
    (μ : Measure Ω) (ν : Measure Ω') [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (R : Ω → ℝ) (R' : Ω' → ℝ) (T : Pair d → Ω → ℝ) (T' : Pair d → Ω' → ℝ)
    (m m' : Pair d → ℝ)
    (hR : Measurable R) (hR' : Measurable R')
    (hposR : ∀ᵐ ω ∂μ, 0 < R ω) (hposR' : ∀ᵐ ω ∂ν, 0 < R' ω)
    (hT : ∀ e, Measurable (T e)) (hT' : ∀ e, Measurable (T' e))
    (hclock : ∀ e, IndepFun R (T e) μ) (hclock' : ∀ e, IndepFun R' (T' e) ν)
    (hm : ∀ e, 0 < m e ∧ LowerEndpoint μ (T e) (m e) ∧ HasExpMoment μ (T e))
    (hm' : ∀ e, 0 < m' e ∧ LowerEndpoint ν (T' e) (m' e) ∧ HasExpMoment ν (T' e))
    (hobs : ∀ e t, observedLogCF μ R (T e) t = observedLogCF ν R' (T' e) t) :
    ∀ e f, m e / m f = m' e / m' f := by
  exact HybridCutoffProof.rate_ratio_identifiability μ ν R R' T T' m m' hR hR' hposR hposR' hT hT' hclock hclock' hm hm' hobs

/-- `thm:ratios` Local characteristic functions and integrable times. -/
theorem rate_ratio_integrable {d : ℕ} {Ω Ω' : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Ω']
    (μ : Measure Ω) (ν : Measure Ω') [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (R : Ω → ℝ) (R' : Ω' → ℝ) (T : Pair d → Ω → ℝ) (T' : Pair d → Ω' → ℝ)
    (m m' : Pair d → ℝ)
    (hR : Measurable R) (hR' : Measurable R')
    (hposR : ∀ᵐ ω ∂μ, 0 < R ω) (hposR' : ∀ᵐ ω ∂ν, 0 < R' ω)
    (hT : ∀ e, Measurable (T e)) (hT' : ∀ e, Measurable (T' e))
    (hclock : ∀ e, IndepFun R (T e) μ) (hclock' : ∀ e, IndepFun R' (T' e) ν)
    (hm : ∀ e, 0 < m e ∧ LowerEndpoint μ (T e) (m e) ∧ Integrable (T e) μ)
    (hm' : ∀ e, 0 < m' e ∧ LowerEndpoint ν (T' e) (m' e) ∧ Integrable (T' e) ν)
    (hobs : ∀ e, ∀ᶠ t in 𝓝 0, observedLogCF μ R (T e) t = observedLogCF ν R' (T' e) t) :
    ∀ e f, m e / m f = m' e / m' f := by
  exact HybridCutoffProof.rate_ratio_integrable μ ν R R' T T' m m' hR hR' hposR hposR' hT hT' hclock hclock' hm hm' hobs

/-- `thm:finite` A trimmed estimate with adversarial contamination. -/
theorem trimmed_bound {n : ℕ} (B : ℕ) (Y X : Fin n → ℝ)
    (corrupt : Finset (Fin n)) (v onset ε ζ : ℝ)
    (hB : corrupt.card ≤ B) (hε : 0 ≤ ε) (hζ : 0 ≤ ζ)
    (hY : ∀ i, onset ≤ Y i)
    (hX : ∀ i ∉ corrupt, |X i - Y i| ≤ ζ)
    (hmany : 2*B+1 ≤ (Finset.univ.filter (fun i => Y i ≤ onset+ε)).card)
    (hv : IsTrimmedValue B X v) :
    onset - ζ ≤ v ∧ v ≤ onset + ε + ζ := by
  exact HybridCutoffProof.trimmed_bound B Y X corrupt v onset ε ζ hB hε hζ hY hX hmany hv

/-- `thm:finite` Simultaneous binomial failure bound. -/
theorem sample_bound {d n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (C : Cycle d) (hC : Valid C) (μ : Measure Ω) [IsProbabilityMeasure μ]
    (Y X : Fin n → Ω → Pair d → ℝ) (estimate : Ω → Pair d → ℝ)
    (B : ℕ) (hn : 2*B < n) (r ε ζ Δ : ℝ) (hr : 0 < r) (hε : 0 < ε) (hζ : 0 ≤ ζ)
    (hsep : SeparatedValues (fun e => r*cutoff C e) Δ) (hgap : 2*(ε+2*ζ) < Δ)
    (hY : ∀ k, Measurable (Y k)) (hind : iIndepFun Y μ)
    (hSupport : ∀ k e, LowerEndpoint μ (fun ω => Y k ω e) (r*cutoff C e))
    (p : Pair d → ℝ)
    (hp : ∀ k e, p e = (μ {ω | Y k ω e ≤ r*cutoff C e+ε}).toReal)
    (hX : ∀ ω, ∃ corrupt : Finset (Fin n), corrupt.card ≤ B ∧
      ∀ k ∉ corrupt, ∀ e, |X k ω e - Y k ω e| ≤ ζ)
    (hest : ∀ ω e, IsTrimmedValue B (fun k => X k ω e) (estimate ω e)) :
    (μ {ω | decode (cycleOrder C) (estimate ω) (ε+2*ζ) ≠ some (C.hybrid, C.rootSide)}).toReal
      ≤ ∑ e : Pair d, binomialTail n B (p e) := by
  exact HybridCutoffProof.sample_bound C hC μ Y X estimate B hn r ε ζ Δ hr hε hζ hsep hgap hY hind hSupport p hp hX hest

/-- `lem:pool` Strict ordering of the transformed means by coupling. -/
theorem coupled_time {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X Y : Ω → ℝ) (φ : Ω → ℝ → ℝ) (hφ : ∀ᵐ ω ∂μ, StrictMono (φ ω))
    (hx : Integrable (fun ω => φ ω (X ω)) μ) (hy : Integrable (fun ω => φ ω (Y ω)) μ)
    (hle : ∀ᵐ ω ∂μ, X ω ≤ Y ω) (hlt : 0 < μ {ω | X ω < Y ω}) :
    (∫ ω, φ ω (X ω) ∂μ) < ∫ ω, φ ω (Y ω) ∂μ := by
  exact HybridCutoffProof.coupled_time μ X Y φ hφ hx hy hle hlt

/-- `lem:pool` Pooling conditional cherry and score moments. -/
theorem parental_pool (i j : Fin 3) (γ p q u v g l : ℝ) :
    (pool i j γ p q u v g l).moments =
      fun w k => γ * parental i p u g w k + (1-γ) * parental j q v l w k := by
  exact HybridCutoffProof.parental_pool i j γ p q u v g l

/-- `thm:triplet` Hybrid recovery from separated contrasts. -/
theorem triplet_recovery {d : ℕ} {J : Type*} (names : J → Fin 3 → Fin d) (h : Fin d)
    (R : J → Routes) (X : J → Triple) (η : ℝ) (hn : 0 ≤ η)
    (hg : ∀ j, (R j).geometry (names j) h) (hm : ∀ j, (R j).margin η)
    (hw : ∃ j, (R j).witness η)
    (hx : ∀ j w i, X j w i ∈ Set.Icc 0 1)
    (hp : ∀ j w i, (R j).moments w i ∈ Set.Icc 0 1)
    (he : ∀ j w i, |X j w i - (R j).moments w i| ≤ η) :
    reports names X η = {h} := by
  exact HybridCutoffProof.triplet_recovery names h R X η hn hg hm hw hx hp he

/-- `thm:scan` Order-free hybrid and root-side recovery. -/
theorem scan_recovery {d : ℕ} {J : Type*} (names : J → Fin 3 → Fin d) (C : Cycle d)
    (hC : attachments C) (hc : coversDown C names)
    (R : J → Routes) (X : J → Triple) (η : ℝ) (hn : 0 ≤ η)
    (hg : ∀ j, (R j).onCycle C (names j)) (hm : ∀ j, (R j).separation η)
    (hx : ∀ j w i, X j w i ∈ Set.Icc 0 1)
    (hp : ∀ j w i, (R j).moments w i ∈ Set.Icc 0 1)
    (he : ∀ j w i, |X j w i - (R j).moments w i| ≤ η) :
    orient names X η = ({C.hybrid}, {x | C.rootSide = some x}) := by
  exact HybridCutoffProof.scan_recovery names C hC hc R X η hn hg hm hx hp he

/-- `thm:order` Recovery of ancestry along the two source paths. -/
theorem order_recovery {d : ℕ} {J : Type*} (names : J → Fin 3 → Fin d) (C : Cycle d)
    (hC : attachments C) (hc : coversDown C names)
    (R : J → Routes) (X : J → Triple) (η : ℝ) (hn : 0 ≤ η)
    (hg : ∀ j, (R j).onCycle C (names j)) (hm : ∀ j, (R j).separation η)
    (ht : ∀ j, (R j).pathTimes C (names j))
    (hx : ∀ j w i, X j w i ∈ Set.Icc 0 1)
    (hp : ∀ j w i, (R j).moments w i ∈ Set.Icc 0 1)
    (he : ∀ j w i, |X j w i - (R j).moments w i| ≤ η) :
    ∀ x y, orderScan names X η x y ↔ precedes C x y := by
  exact HybridCutoffProof.order_recovery names C hC hc R X η hn hg hm ht hx hp he

/-- `thm:sample` Concentration for a specified family of tests. -/
theorem triplet_sample {d n : ℕ} {J Ω : Type*} [Fintype J] [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (hn : 0 < n)
    (names : J → Fin 3 → Fin d) (h : Fin d) (R : J → Routes)
    (Y X : Fin n → Ω → J → Triple)
    (t δ η : ℝ) (B : ℕ) (ht : 0 < t) (hδ : 0 ≤ δ) (hη : t + δ + B / (n : ℝ) ≤ η)
    (hg : ∀ j, (R j).geometry (names j) h) (hm : ∀ j, (R j).margin η)
    (hw : ∃ j, (R j).witness η)
    (hY : ∀ k, Measurable (Y k)) (hind : iIndepFun Y μ)
    (hmean : ∀ k j w i, (∫ ω, Y k ω j w i ∂μ) = (R j).moments w i)
    (hy : ∀ k ω j w i, Y k ω j w i ∈ Set.Icc 0 1)
    (hx : ∀ k ω j w i, X k ω j w i ∈ Set.Icc 0 1)
    (hbad : ∀ ω, ∃ bad : Finset (Fin n), bad.card ≤ B ∧
      ∀ k ∉ bad, ∀ j w i, |X k ω j w i - Y k ω j w i| ≤ δ) :
    μ.real {ω | reports names (tripleMeans (fun k => X k ω)) η ≠ {h}} ≤
      12 * (Fintype.card J : ℝ) * Real.exp (-2 * (n : ℝ) * t^2) := by
  exact HybridCutoffProof.triplet_sample μ hn names h R Y X t δ η B ht hδ hη hg hm hw hY hind hmean hy hx hbad

/-- `thm:sample` Concentration for the complete triple scan. -/
theorem scan_sample {d n : ℕ} {J Ω : Type*} [Fintype J] [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (hn : 0 < n)
    (names : J → Fin 3 → Fin d) (C : Cycle d) (hC : attachments C) (hc : coversDown C names) (R : J → Routes)
    (Y X : Fin n → Ω → J → Triple)
    (t δ η : ℝ) (B : ℕ) (ht : 0 < t) (hδ : 0 ≤ δ) (hη : t + δ + B / (n : ℝ) ≤ η)
    (hg : ∀ j, (R j).onCycle C (names j)) (hm : ∀ j, (R j).separation η)
    (htime : ∀ j, (R j).pathTimes C (names j))
    (hY : ∀ k, Measurable (Y k)) (hind : iIndepFun Y μ)
    (hmean : ∀ k j w i, (∫ ω, Y k ω j w i ∂μ) = (R j).moments w i)
    (hy : ∀ k ω j w i, Y k ω j w i ∈ Set.Icc 0 1)
    (hx : ∀ k ω j w i, X k ω j w i ∈ Set.Icc 0 1)
    (hbad : ∀ ω, ∃ bad : Finset (Fin n), bad.card ≤ B ∧
      ∀ k ∉ bad, ∀ j w i, |X k ω j w i - Y k ω j w i| ≤ δ) :
    μ.real {ω | ¬ (orient names (tripleMeans (fun k => X k ω)) η =
      ({C.hybrid}, {x | C.rootSide = some x}) ∧
      ∀ x y, orderScan names (tripleMeans (fun k => X k ω)) η x y ↔ precedes C x y)} ≤
      12 * (Fintype.card J : ℝ) * Real.exp (-2 * (n : ℝ) * t^2) := by
  exact HybridCutoffProof.scan_sample μ hn names C hC hc R Y X t δ η B ht hδ hη hg hm htime hY hind hmean hy hx hbad

end HybridCutoff
