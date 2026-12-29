module

public import RateMoment.StatisticDefs
public import RateMoment.Laws

@[expose] public section

noncomputable section
open scoped Classical BigOperators

namespace RateMoment

open MeasureTheory Set Filter Topology

variable {μ ν : Measure ℝ} {d : ℕ} {fin : Bool} {cap : Option ℝ} {t : ℝ}

theorem lawMix_zero (μ ν : Measure ℝ) : lawMix μ ν 0 = μ := by simp [lawMix]

theorem lawMix_one (μ ν : Measure ℝ) : lawMix μ ν 1 = ν := by simp [lawMix]

theorem lawMix_ae {p : ℝ → Prop} (hp : ∀ᵐ x ∂μ, p x) (hq : ∀ᵐ x ∂ν, p x) (t : ℝ) :
    ∀ᵐ x ∂lawMix μ ν t, p x := by
  exact ae_add_measure_iff.mpr ⟨Measure.ae_smul_measure hp _, Measure.ae_smul_measure hq _⟩

theorem integral_lawMix {f : ℝ → ℝ} (hμ : Integrable f μ) (hν : Integrable f ν)
    (ht : t ∈ Icc (0 : ℝ) 1) :
    (∫ x, f x ∂lawMix μ ν t) =
      (1-t) * (∫ x, f x ∂μ) + t * (∫ x, f x ∂ν) := by
  rw [lawMix, integral_add_measure (hμ.smul_measure ENNReal.ofReal_ne_top)
    (hν.smul_measure ENNReal.ofReal_ne_top), integral_smul_measure, integral_smul_measure,
    ENNReal.toReal_ofReal (sub_nonneg.mpr ht.2), ENNReal.toReal_ofReal ht.1,
    smul_eq_mul, smul_eq_mul]

theorem lawMix_admissible (hμ : admissible d μ) (hν : admissible d ν)
    (ht : t ∈ Icc (0 : ℝ) 1) : admissible d (lawMix μ ν t) := by
  let := hμ.1
  let := hν.1
  refine ⟨⟨?_⟩,lawMix_ae hμ.2.1 hν.2.1 t,fun k hk =>
    ((hμ.2.2 k hk).smul_measure ENNReal.ofReal_ne_top).add_measure
      ((hν.2.2 k hk).smul_measure ENNReal.ofReal_ne_top)⟩
  simp [lawMix, ← ENNReal.ofReal_add (sub_nonneg.mpr ht.2) ht.1]

theorem lawMoment_mix (hμ : admissible d μ) (hν : admissible d ν)
    (ht : t ∈ Icc (0 : ℝ) 1) (k : ℕ) (hk : k ≤ d) :
    lawMoment (lawMix μ ν t) k = (1-t) * lawMoment μ k + t * lawMoment ν k :=
  integral_lawMix (hμ.2.2 k hk) (hν.2.2 k hk) ht

theorem lawLaplace_mix (hμ : admissible d μ) (hν : admissible d ν)
    (ht : t ∈ Icc (0 : ℝ) 1) {u : ℝ} (hu : 0 ≤ u) :
    lawLaplace (lawMix μ ν t) u = (1-t) * lawLaplace μ u + t * lawLaplace ν u :=
  integral_lawMix (integrable_transform hμ hu) (integrable_transform hν hu) ht

theorem lawMix_mem (hμ : μ ∈ lawClass d fin cap) (hν : ν ∈ lawClass d fin cap)
    (ht : t ∈ Icc (0 : ℝ) 1) : lawMix μ ν t ∈ lawClass d fin cap := by
  refine ⟨lawMix_admissible hμ.1 hν.1 ht,?_,?_⟩
  · intro hf
    obtain ⟨s,hs,hsμ⟩ := hμ.2.1 hf
    obtain ⟨r,hr,hrν⟩ := hν.2.1 hf
    exact ⟨s ∪ r,hs.union hr,lawMix_ae (hsμ.mono fun _ hx => Or.inl hx)
      (hrν.mono fun _ hx => Or.inr hx) t⟩
  · intro M hc
    obtain ⟨hm,hm1,hm2⟩ := hμ.2.2 M hc
    obtain ⟨hn,hn1,hn2⟩ := hν.2.2 M hc
    refine ⟨lawMix_admissible hm hn ht,?_,?_⟩
    · rw [lawMoment_mix hm hn ht 1 (by decide),hm1,hn1]
      ring
    · rw [lawMoment_mix hm hn ht 2 (by decide)]
      calc
        _ ≤ (1-t)*M + t*M := add_le_add
          (mul_le_mul_of_nonneg_left hm2 (sub_nonneg.mpr ht.2))
          (mul_le_mul_of_nonneg_left hn2 ht.1)
        _ = M := by ring

theorem cap_with_slack (hc : ∀ M : ℝ, cap = some M → 1 < M) :
    ∃ M : ℝ, 1 < M ∧ ∀ B, cap = some B → M ≤ B := by
  cases cap with
  | none => exact ⟨2,by norm_num,by simp⟩
  | some M => exact ⟨M,hc M rfl,by simp⟩

variable {ι : Type} [Fintype ι]

theorem atomic_lawClass (d : ℕ) (fin : Bool) (ρ : RateLaw ι)
    (hp : Positive ρ) (hc : ∀ M, cap = some M → secondMoment ρ ≤ M) :
    atomic ρ.weight ρ.rate ∈ lawClass d fin cap := by
  have hs := positive_supported ρ hp
  refine ⟨atomic_admissible _ _ _ hs,?_,?_⟩
  · intro _
    refine ⟨range ρ.rate,finite_range _,?_⟩
    rw [ae_iff,atomic,sum_apply]
    apply Finset.sum_eq_zero
    intro i _
    simp [Measure.dirac_apply]
  · intro M hM
    refine ⟨atomic_admissible _ _ _ hs,?_,?_⟩
    · rw [lawMoment,atomic_average _ _ hs]
      simpa [average] using ρ.mean
    · rw [lawMoment,atomic_average _ _ hs]
      exact hc M hM

theorem chain_eq {Y : Type*} (f : ℝ → Y) {s : Set ℝ} (hs : IsPreconnected s)
    (hl : ∀ x ∈ s, ∀ᶠ y in 𝓝[s] x, f x = f y)
    {x y : ℝ} (hx : x ∈ s) (hy : y ∈ s) : f x = f y :=
  hs.induction₂ (fun a b => f a = f b) hl
    (fun _ _ _ _ _ _ hab hbc => hab.trans hbc) (fun _ _ _ _ hab => hab.symm) hx hy

end RateMoment
