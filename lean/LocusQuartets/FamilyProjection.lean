module

public import LocusQuartets.Family

set_option autoImplicit false

@[expose] public noncomputable section

namespace LocusQuartets

open MeasureTheory ProbabilityTheory

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : Ω → ℝ} {K : Ω → ℕ}

/-- A measurable count partitions a single-family test. Lifting this
test to the independent product gives every marginal and independence. -/
theorem product_strata (hK : Measurable K) (hx : Measurable X)
    (row : ℕ → Set ℝ → ℝ)
    (h : ∀ k (A : Set ℝ), MeasurableSet A →
      μ.real {ω | K ω = k ∧ X ω ∈ A} = row k A) :
    Replicates (Measure.infinitePi (fun _ : ℕ => μ)) (fun i ω => X (ω i))
      (fun A => ∑' k, row k A) := by
  refine ⟨fun i => hx.comp (measurable_pi_apply i),?_,?_⟩
  · intro i A hA
    let S (k : ℕ) := {ω | K ω = k ∧ X ω ∈ A}
    have hdj : Pairwise (fun i j => Disjoint (S i) (S j)) :=
      fun _ _ h => Set.disjoint_left.mpr fun _ a b => h (a.1.symm.trans b.1)
    have hm : ∀ k, MeasurableSet (S k) :=
      fun k => (hK (measurableSet_singleton k)).inter (hx hA)
    have he : X ⁻¹' A = ⋃ k, S k := by ext; simp [S]
    change ((Measure.infinitePi (fun _ : ℕ => μ))
      ((Function.eval i) ⁻¹' (X ⁻¹' A))).toReal = _
    rw [← Measure.map_apply (measurable_pi_apply i) (hx hA),
      Measure.infinitePi_map_eval,he,measure_iUnion hdj hm,
      ENNReal.tsum_toReal_eq (fun k => measure_ne_top μ (S k))]
    exact tsum_congr fun k => h k A hA
  · have hi : iIndepFun (fun (i : ℕ) (ω : ℕ → Ω) => X (ω i))
        (Measure.infinitePi (fun _ : ℕ => μ)) :=
      iIndepFun_infinitePi (X := fun _ => X) (fun _ => hx)
    exact fun _ _ h => hi.indepFun h

/-- The joint probabilities with a particular proposal count give its
contribution to the mean, before summing over the possible counts. -/
theorem Family.stratum_integral (b : Family) {z : ℝ} (hz : 0 ≤ z)
    (k : ℕ) (hx : Measurable X) (h : ∀ A : Set ℝ, MeasurableSet A →
      μ.real {ω | K ω = k ∧ X ω ∈ A} = proposals z k * (b k).run (A.indicator 1)) :
    IntegrableOn X {ω | K ω = k} μ ∧
    (∫ ω in {ω | K ω = k}, X ω ∂μ) = proposals z k * (b k).run id := by
  let ν := μ.restrict {ω | K ω = k}
  have : IsFiniteMeasure (b.part hz k) :=
    ⟨by rw [b.part_univ]; exact ENNReal.ofReal_lt_top⟩
  have he : ν.map X = b.part hz k := by
    apply Measure.ext
    intro A hA
    have eq := (h A hA).trans (b.part_spec hz k (A.indicator 1)).2.symm
    rw [integral_indicator_one hA] at eq
    rw [Measure.map_apply hx hA,show ν = μ.restrict {ω | K ω = k} by rfl,
      Measure.restrict_apply (hx hA),Set.inter_comm]
    exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp eq
  obtain ⟨hi,ht⟩ := b.part_spec hz k id
  rw [← he] at hi ht
  rw [integral_map hx.aemeasurable measurable_id.aestronglyMeasurable] at ht
  exact ⟨(integrable_map_measure measurable_id.aestronglyMeasurable hx.aemeasurable).mp hi,ht⟩

end LocusQuartets
