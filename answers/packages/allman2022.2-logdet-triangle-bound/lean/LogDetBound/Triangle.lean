module

public import LogDetBound.Rigidity
public import LogDetBound.Mixture

@[expose] public section
namespace LogDetBound

noncomputable section

open Matrix MeasureTheory
variable {ι Ω : Type*} [Fintype ι] [DecidableEq ι] [MeasurableSpace Ω]

theorem network_positive (μ : Measure Ω) [IsProbabilityMeasure μ] (f : Ω → Draw ι)
    (h : SiteIntegrable μ f) : (sisters μ f).PosDef ∧ (outgroup μ f).PosDef := by
  obtain ⟨ha,hb⟩ := average_symmetry μ f
  refine ⟨symmetric_positive _ ha ?_, symmetric_positive _ hb (network_cross_strict μ f h)⟩
  intro x hx
  have hz : x + 0 ≠ 0 := by simpa
  simpa [blockForm,bilinear] using network_block_strict μ f h x 0 hz

theorem network_separation [Nontrivial ι] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (f : Ω → Draw ι) (h : SiteIntegrable μ f) : sisters μ f ≠ diagonal (marginal μ f) := by
  obtain ⟨i,j,hij⟩ := exists_pair_ne ι
  intro he
  have hp := network_entry_pos μ f h i j
  rw [he,diagonal_apply_ne _ hij] at hp
  exact lt_irrefl _ hp

theorem network_determinants [Nontrivial ι] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (f : Ω → Draw ι) (h : SiteIntegrable μ f) :
    (sisters μ f).det < (diagonal (marginal μ f)).det ∧
    (outgroup μ f).det ^ 2 < (sisters μ f).det * (diagonal (marginal μ f)).det := by
  have hp := positive_marginal μ f h
  have hn := network_separation μ f h
  obtain ⟨ha,hb⟩ := network_positive μ f h
  exact ⟨strict_ceiling hp ha hn (network_ceiling μ f h),
    strict_block_bound hp (average_symmetry μ f).1 hn hb.det_pos.ne'
      (network_block_nonneg μ f h) (network_block_strict μ f h)⟩

theorem network_distances [Nontrivial ι] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (f : Ω → Draw ι) (h : SiteIntegrable μ f) :
    0 < logDet (marginal μ f) (sisters μ f) ∧
    logDet (marginal μ f) (sisters μ f) < 2 * logDet (marginal μ f) (outgroup μ f) := by
  obtain ⟨ha,hb⟩ := network_positive μ f h
  obtain ⟨hc,ht⟩ := network_determinants μ f h
  exact distance_interval (positive_marginal μ f h) ha.det_pos hb.det_pos hc ht

theorem normalized_triangle_strict [Nontrivial ι] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (f : Ω → Draw ι) (h : SiteIntegrable μ f) :
    0 < normalizedSister (marginal μ f) (sisters μ f) (outgroup μ f) ∧
    normalizedSister (marginal μ f) (sisters μ f) (outgroup μ f) < 1 / 2 := by
  obtain ⟨ha,hb⟩ := network_distances μ f h
  exact normalize_interval ha hb

end

end LogDetBound
