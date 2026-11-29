import Multilocus.Types
import Multilocus.Mixture
import Multilocus.Certificates
import Multilocus.JC

namespace Multilocus

local attribute [instance] Classical.propDecidable
open scoped BigOperators
open MeasureTheory

/-- No compactness of the competing parameter space is needed for this separation. -/
theorem uniform_rank_gap {A I T Θ : Type*} [Fintype A] [Fintype I] [DecidableEq I]
    [Fintype T] [Nonempty T] (p : Law A) (q : Θ → Law A) (which : Θ → T)
    (events : T → I → I → Finset A) (hc : 0 < detConstant I)
    (hp : ∀ t, (eventMatrix p (events t)).det ≠ 0)
    (hq : ∀ θ, (eventMatrix (q θ) (events (which θ))).rank < Fintype.card I) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 2 ∧ ∀ θ, δ ≤ l1 p (q θ) := by
  let g := fun t => |(eventMatrix p (events t)).det| / detConstant I
  have hg : ∀ t, 0 < g t := fun t => div_pos (abs_pos.mpr (hp t)) hc
  obtain ⟨δ,hδ,hδ2,hgδ⟩ := finite_positive_margin g hg
  refine ⟨δ,hδ,hδ2,?_⟩
  intro θ
  exact determinant_gap p (q θ) (events (which θ)) hc
    ((le_div_iff₀ hc).mp (hgδ (which θ))) (hq θ)

/-- The theorem applies directly to integrated shared-genealogy block probabilities. -/
theorem integrated_rank_bound {G A I J Θ : Type*} [MeasurableSpace G]
    [Fintype A] [Fintype I] [DecidableEq I] [Fintype J]
    (μ₀ : Measure G) [IsProbabilityMeasure μ₀]
    (k₀ : G → Law A) (hm₀ : ∀ z, AEStronglyMeasurable (fun g => (k₀ g).mass z) μ₀)
    (μ : Θ → Measure G) [∀ θ, IsProbabilityMeasure (μ θ)]
    (k : Θ → G → Law A)
    (hm : ∀ θ z, AEStronglyMeasurable (fun g => (k θ g).mass z) (μ θ))
    (bad : Θ → Prop) (m n : J → ℕ) (a δ : ℝ)
    (ha : 0 < a) (hδ : 0 ≤ δ) (hδ2 : δ ≤ 2) (hc : 0 < detConstant I)
    (hcert : ∀ θ, bad θ → ∃ events : I → I → Finset A,
      δ * detConstant I ≤ |(eventMatrix (siteLaw μ₀ k₀ hm₀) events).det| ∧
      (eventMatrix (siteLaw (μ θ) (k θ) (hm θ)) events).rank < Fintype.card I) :
    let p := fun j => integratedLaw μ₀ k₀ hm₀ (m j)
    let q := fun θ j => integratedLaw (μ θ) (k θ) (hm θ) (m j)
    eventMass (dataLaw p n) (misleading p q bad n a) ≤
      (typeCount (fun j => Block A (m j)) n : ℝ) *
        (1 - δ ^ 2 / 8) ^ (∑ j, n j) / a := by
  dsimp only
  apply multilocus_marginal_bound _ _ bad (fun _ => Prod.fst) n a δ ha hδ hδ2
  intro θ hθ j
  rw [integrated_push_first, integrated_push_first]
  obtain ⟨events,hd,hr⟩ := hcert θ hθ
  exact determinant_gap _ _ events hc hd hr

/-- Linear symmetry witnesses give the rooted-tree version for clocked models. -/
theorem integrated_symmetry_bound {G A J Θ : Type*} [MeasurableSpace G]
    [Fintype A] [Fintype J]
    (μ₀ : Measure G) [IsProbabilityMeasure μ₀]
    (k₀ : G → Law A) (hm₀ : ∀ z, AEStronglyMeasurable (fun g => (k₀ g).mass z) μ₀)
    (μ : Θ → Measure G) [∀ θ, IsProbabilityMeasure (μ θ)]
    (k : Θ → G → Law A)
    (hm : ∀ θ z, AEStronglyMeasurable (fun g => (k θ g).mass z) (μ θ))
    (bad : Θ → Prop) (m n : J → ℕ) (a δ : ℝ)
    (ha : 0 < a) (hδ : 0 ≤ δ) (hδ2 : δ ≤ 2)
    (hcert : ∀ θ, bad θ → ∃ s t : Finset A,
      δ ≤ |(∑ z ∈ s, (siteLaw μ₀ k₀ hm₀).mass z) -
        ∑ z ∈ t, (siteLaw μ₀ k₀ hm₀).mass z| ∧
      (∑ z ∈ s, (siteLaw (μ θ) (k θ) (hm θ)).mass z) =
        ∑ z ∈ t, (siteLaw (μ θ) (k θ) (hm θ)).mass z) :
    let p := fun j => integratedLaw μ₀ k₀ hm₀ (m j)
    let q := fun θ j => integratedLaw (μ θ) (k θ) (hm θ) (m j)
    eventMass (dataLaw p n) (misleading p q bad n a) ≤
      (typeCount (fun j => Block A (m j)) n : ℝ) *
        (1 - δ ^ 2 / 8) ^ (∑ j, n j) / a := by
  dsimp only
  apply multilocus_marginal_bound _ _ bad (fun _ => Prod.fst) n a δ ha hδ hδ2
  intro θ hθ j
  rw [integrated_push_first, integrated_push_first]
  obtain ⟨s,t,hd,heq⟩ := hcert θ hθ
  exact hd.trans (symmetry_separation _ _ s t heq)

/-- Each wrong candidate may use either a symmetry or its own matrix dimension. -/
theorem integrated_certified_bound {G A J Θ : Type*} [MeasurableSpace G]
    [Fintype A] [Fintype J]
    (μ₀ : Measure G) [IsProbabilityMeasure μ₀]
    (k₀ : G → Law A) (hm₀ : ∀ z, AEStronglyMeasurable (fun g => (k₀ g).mass z) μ₀)
    (μ : Θ → Measure G) [∀ θ, IsProbabilityMeasure (μ θ)]
    (k : Θ → G → Law A)
    (hm : ∀ θ z, AEStronglyMeasurable (fun g => (k θ g).mass z) (μ θ))
    (bad : Θ → Prop) (m n : J → ℕ) (a δ : ℝ)
    (ha : 0 < a) (hδ : 0 ≤ δ) (hδ2 : δ ≤ 2)
    (hcert : ∀ θ, bad θ →
      (∃ s t : Finset A,
        δ ≤ |(∑ z ∈ s, (siteLaw μ₀ k₀ hm₀).mass z) -
          ∑ z ∈ t, (siteLaw μ₀ k₀ hm₀).mass z| ∧
        (∑ z ∈ s, (siteLaw (μ θ) (k θ) (hm θ)).mass z) =
          ∑ z ∈ t, (siteLaw (μ θ) (k θ) (hm θ)).mass z) ∨
      (∃ r : ℕ, 0 < r ∧ ∃ events : Fin r → Fin r → Finset A,
        δ * ((r : ℝ) * r.factorial) ≤ |(eventMatrix (siteLaw μ₀ k₀ hm₀) events).det| ∧
        (eventMatrix (siteLaw (μ θ) (k θ) (hm θ)) events).rank < r) ∨
      (∃ r : ℕ, 0 < r ∧ ∃ events₁ events₂ : Fin r → Fin r → Finset A,
        δ * ((r : ℝ) * r.factorial) ≤
          |(eventMatrix (siteLaw μ₀ k₀ hm₀) events₁).det -
            (eventMatrix (siteLaw μ₀ k₀ hm₀) events₂).det| ∧
        eventMatrix (siteLaw (μ θ) (k θ) (hm θ)) events₁ =
          eventMatrix (siteLaw (μ θ) (k θ) (hm θ)) events₂)) :
    let p := fun j => integratedLaw μ₀ k₀ hm₀ (m j)
    let q := fun θ j => integratedLaw (μ θ) (k θ) (hm θ) (m j)
    eventMass (dataLaw p n) (misleading p q bad n a) ≤
      (typeCount (fun j => Block A (m j)) n : ℝ) *
        (1 - δ ^ 2 / 8) ^ (∑ j, n j) / a := by
  dsimp only
  apply multilocus_marginal_bound _ _ bad (fun _ => Prod.fst) n a δ ha hδ hδ2
  intro θ hθ j
  rw [integrated_push_first, integrated_push_first]
  rcases hcert θ hθ with hs | hr | hd
  · obtain ⟨s,t,hd,heq⟩ := hs
    exact hd.trans (symmetry_separation _ _ s t heq)
  · obtain ⟨r,hr,events,hd,hrank⟩ := hr
    have hc : 0 < detConstant (Fin r) := by
      rw [detConstant_eq]
      simp only [Fintype.card_fin]
      exact mul_pos (by exact_mod_cast hr) (by exact_mod_cast Nat.factorial_pos r)
    apply determinant_gap _ _ events hc
    · simpa only [detConstant_eq, Fintype.card_fin] using hd
    · simpa only [Fintype.card_fin] using hrank
  · obtain ⟨r,hr,events₁,events₂,hd,heq⟩ := hd
    have hc : 0 < detConstant (Fin r) := by
      rw [detConstant_eq]
      simp only [Fintype.card_fin]
      exact mul_pos (by exact_mod_cast hr) (by exact_mod_cast Nat.factorial_pos r)
    apply symmetry_determinant_gap _ _ events₁ events₂ hc _ heq
    simpa only [detConstant_eq, Fintype.card_fin] using hd

theorem block_card {A : Type*} [Fintype A] (m : ℕ) :
    Fintype.card (Block A m) = Fintype.card A ^ (m + 1) := by
  classical
  simp [Block, Fintype.card_prod, Fintype.card_fun, pow_succ, mul_comm]

/-- Log-likelihood tolerance `e` contributes the exact factor exp(e/2). -/
theorem log_tolerance_factor (T r : ℝ) (N : ℕ) (e : ℝ) :
    T * r ^ N / Real.exp (-e / 2) = T * r ^ N * Real.exp (e / 2) := by
  rw [div_eq_mul_inv, ← Real.exp_neg]
  congr 2
  ring

/-- Turning the geometric certificate into the advertised exponential expression. -/
theorem exponential_envelope (T δ e : ℝ) (N : ℕ) (hT : 0 ≤ T)
    (hδ : 0 ≤ δ) (hδ2 : δ ≤ 2) :
    T * (1 - δ ^ 2 / 8) ^ N * Real.exp (e / 2) ≤
      T * Real.exp (-(N : ℝ) * δ ^ 2 / 8 + e / 2) := by
  have hr : 0 ≤ 1 - δ ^ 2 / 8 := by nlinarith
  have hbase : 1 - δ ^ 2 / 8 ≤ Real.exp (-δ ^ 2 / 8) := by
    have h := Real.add_one_le_exp (-δ ^ 2 / 8)
    linarith
  have hp := pow_le_pow_left₀ hr hbase N
  calc
    T * (1 - δ ^ 2 / 8) ^ N * Real.exp (e / 2)
      ≤ T * Real.exp (-δ ^ 2 / 8) ^ N * Real.exp (e / 2) := by
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hp hT) (Real.exp_nonneg _)
    _ = T * Real.exp (-(N : ℝ) * δ ^ 2 / 8 + e / 2) := by
      rw [← Real.exp_natCast_mul, mul_assoc, ← Real.exp_add]
      congr 2
      ring

/-- Explicit all-sample constants for an exponential error bound. -/
theorem polynomial_exponential_envelope (d N : ℕ) (c : ℝ) (hc : 0 < c) :
    ((N : ℝ) + 1) ^ d * Real.exp (-2 * c * N) ≤
      ((d.factorial : ℝ) / c ^ d * Real.exp c) * Real.exp (-c * N) := by
  have hf : 0 < (d.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos d
  have hcp : 0 < c ^ d := pow_pos hc d
  have ht := Real.pow_div_factorial_le_exp
    (show 0 ≤ c * ((N : ℝ) + 1) by positivity) d
  rw [mul_pow] at ht
  have hmul := (div_le_iff₀ hf).mp ht
  have hp : ((N : ℝ) + 1) ^ d ≤ (d.factorial : ℝ) / c ^ d *
      Real.exp (c * ((N : ℝ) + 1)) := by
    have hdiv : ((N : ℝ) + 1) ^ d ≤
        (Real.exp (c * ((N : ℝ) + 1)) * d.factorial) / c ^ d := by
      apply (le_div_iff₀ hcp).mpr
      simpa only [mul_comm] using hmul
    simpa only [div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] using hdiv
  calc
    ((N : ℝ) + 1) ^ d * Real.exp (-2 * c * N)
      ≤ ((d.factorial : ℝ) / c ^ d * Real.exp (c * ((N : ℝ) + 1))) *
          Real.exp (-2 * c * N) := mul_le_mul_of_nonneg_right hp (Real.exp_nonneg _)
    _ = ((d.factorial : ℝ) / c ^ d * Real.exp c) * Real.exp (-c * N) := by
      simp only [mul_assoc, ← Real.exp_add]
      congr 2
      ring

end Multilocus
