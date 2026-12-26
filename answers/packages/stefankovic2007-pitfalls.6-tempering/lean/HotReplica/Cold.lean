module
public import HotReplica.Scores
import Mathlib.Tactic
@[expose] public noncomputable section
namespace HotReplica
open MeasureTheory Set
open scoped Classical

theorem barrier {X S W I : Type*} [MeasurableSpace X] [Fintype S] [MeasurableSpace W]
    [Fintype I] [DecidableEq I]
    (top : X → Tree5) (A : Tree5 → Set X) (C : Set X) (peak : Tree5 → Prop)
    (ha : ∀ t x, x ∈ A t ↔ top x = t)
    (hc : ∀ x, x ∈ C ↔ top x ≠ peakOne ∧ top x ≠ peakTwo)
    (hpeak : ∀ t, peak t ↔ t = peakOne ∨ t = peakTwo)
    (μ : Measure W) [IsProbabilityMeasure μ] (ν : I → Measure X)
    [∀ i, IsProbabilityMeasure (ν i)] (Y : ℕ → W → I → X)
    (hA : ∀ t, MeasurableSet (A t)) (hC : MeasurableSet C)
    (hY : ∀ n, Measurable (Y n)) (hlaw : ∀ n, μ.map (Y n) = Measure.pi ν)
    (hmove : ∀ ω n, replicaStep (move top) (Y n ω) (Y (n+1) ω))
    (m : Measure X) (q : I → X → ℝ) (z : X → S → ℝ) (p f : S → ℝ)
    (D : Tree5 → Set X) (beta Z : I → ℝ)
    {L U e N b K : ℝ} (hN : 0 ≤ N) (he : 0 ≤ e) (he' : e ≤ 1)
    (freq : ∀ s, (1-e)*p s ≤ f s ∧ f s ≤ (1+e)*p s) (hz : ∀ x s, z x s ≤ 0)
    (low : ∀ t, peak t → ∀ x ∈ D t, L ≤ score p (z x))
    (high : ∀ x ∈ C, score p (z x) ≤ U)
    (gap : 0 < (1+e)*L - (1-e)*U)
    (hb : 0 ≤ b) (hbeta : ∀ i, b ≤ beta i)
    (hD : ∀ t, peak t → MeasurableSet (D t)) (sub : ∀ t, peak t → D t ⊆ A t)
    (hq : ∀ i x, 0 ≤ q i x) (hint : ∀ i, Integrable (q i) m)
    (hf : ∀ i, Integrable (fun x => Real.exp (beta i * (N * score f (z x))) * q i x) m)
    (hp : ∀ i t, peak t → 0 < ∫ x in D t, q i x ∂m)
    (hK : ∀ i t, peak t → (∫ x in C, q i x ∂m) / (∫ x in D t, q i x ∂m) ≤ K)
    (Kpos : 0 ≤ K) (hZ : ∀ i, 0 < Z i)
    (law : ∀ i E, MeasurableSet E → (ν i).real E =
      temperedMass m (fun x => N * score f (z x)) (q i) (beta i) E / Z i)
    (cold : I) :
    ∃ t, peak t ∧ ∀ n : ℕ,
      1 / 2 - (n : ℝ) * (Fintype.card I : ℝ) * K *
        Real.exp (-b * (N * ((1+e)*L - (1-e)*U))) ≤
      conditionalEvent μ (atTime Y (allIn (A t)) 0)
        (atTime Y {x | x cold ∈ A t} n) - (ν cold).real (A t) := by
  obtain ⟨hne,h12,h21⟩ := peaks_not_adjacent
  have dis : Disjoint (A peakOne) (A peakTwo) := Set.disjoint_left.mpr fun x hx hy =>
    hne (((ha _ _).mp hx).symm.trans ((ha _ _).mp hy))
  obtain ⟨t, ht, small⟩ : ∃ t, peak t ∧ (ν cold).real (A t) ≤ 1/2 := by
    rcases choose_cold_peak (ν cold) (hA _) dis with h | h
    · exact ⟨_, (hpeak _).mpr (.inl rfl), h⟩
    · exact ⟨_, (hpeak _).mpr (.inr rfl), h⟩
  have masses (i : I) : 0 < (ν i).real (A t) ∧ (ν i).real C ≤
      K * Real.exp (-beta i * (N * ((1+e)*L - (1-e)*U))) * (ν i).real (A t) := by
    rw [law i _ (hA t), law i C hC]
    exact ratio m (q i) z p f hN he he' freq hz (low t ht) high (hb.trans (hbeta i))
      (hD t ht) hC (sub t ht) (hq i) (hint i).integrableOn (hint i).integrableOn (hf i)
      (hp i t ht) (hK i t ht) (hZ i)
  refine ⟨t,ht,fun n => coupled_cold_bias_exponential μ ν Y (A t) C (move top)
    beta hbeta (mul_nonneg hN gap.le) Kpos (hA t) hC hY hlaw hmove ?_
    (fun i => (masses i).2) (Finset.prod_pos fun i _ => (masses i).1) cold small n⟩
  intro x hx y xy hy
  rw [hc]
  rw [ha] at hx hy
  rcases (hpeak t).mp ht with rfl | rfl
  · exact topology_exit top adjacent5 h12 hx xy hy
  · exact (topology_exit top adjacent5 h21 hx xy hy).symm

end HotReplica
