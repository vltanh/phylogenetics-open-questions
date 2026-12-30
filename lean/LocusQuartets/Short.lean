module

public import LocusQuartets.Single

@[expose] public noncomputable section

namespace LocusQuartets

open Root MeasureTheory Filter Topology Kingman.Bounded

/-- The parameter x is a lower bound on the quartet's internal length
in coalescent units. The ordinary clock has load m over the whole tree. -/
def Short (agg : Bool) (m x : ℝ) (b : Family) :=
  (∃ a : Kingman.Bounded.Schedule, x ≤ a.internal ∧ ∀ f,
    (b 0).run f = conditional consecutive .unbounded a .xz f) ∧
  Single agg m (b 1)

theorem Short.reduced {agg : Bool} {m x : ℝ} {b : Family} (h : Short agg m x b) :
    Reduced agg m x b := by
  obtain ⟨⟨a,ha,h₀⟩,h₁⟩ := h
  refine ⟨⟨a.internal,ha,fun f => ?_⟩,h₁.reduced⟩
  rw [h₀,conditional_law _ _ _ (by decide : Split.xz ≠ .xy),
    ordinary_signal _ _ (by decide : Split.xz ≠ .xy),guardClock,neg_one_mul]
  ring

namespace Reduced

variable {b : Family} {agg : Bool} {z m x : ℝ}

theorem clear (h : Reduced agg m x b) (hs : z ≤ 1/32) (hx : 0 < x) (hu : x ≤ 1) :
    x/4 < proposals z 0 * (b 0).run id := by
  obtain ⟨a,ha,hb⟩ := h.1
  rw [hb,guardClock,neg_one_mul,fair_id,mul_zero,zero_add,id_eq,mul_one,proposals,pow_zero,mul_one]
  have h₀ : 1/2 < Real.exp (-z) := by linarith [Real.add_one_le_exp (-z)]
  have h₁ : x/2 ≤ 1 - Real.exp (-x) := by
    rw [Real.exp_neg, le_sub_comm, inv_le_iff_one_le_mul₀' (Real.exp_pos _)]
    nlinarith [mul_le_mul_of_nonneg_left (Real.add_one_le_exp x)
      (show 0 ≤ 1-x/2 by linarith)]
  have h₂ : x/2 ≤ 1 - Real.exp (-a) :=
    h₁.trans (sub_le_sub_left (Real.exp_le_exp.mpr (neg_le_neg ha)) _)
  nlinarith [mul_le_mul_of_nonneg_left h₂ (Real.exp_nonneg (-z))]

theorem one (h : Reduced agg m x b) (hz : 0 ≤ z) (hm : 0 ≤ m) :
    -(16*z*m) ≤ proposals z 1 * (b 1).run id := by
  have he : proposals z 1 ≤ z := by simpa using proposals_le_pow hz 1
  linarith [mul_le_mul_of_nonneg_left (h.2.lower hm) (proposals_nonneg hz 1),
    mul_le_mul_of_nonneg_right he hm]

/-- The tail includes all ordinary mergers on histories with multiple
proposals and all outcomes of the bounded daughter coalescents. -/
theorem bound (h : Reduced agg m x b) (hz : 0 ≤ z) (hs : z ≤ 1/32)
    (hm : 0 ≤ m) (hx : 0 < x) (hu : x ≤ 1) :
    x/4 - (16*z*m + 97*z^2) < b.mean z := by
  have ht := (abs_le.mp (proposal_tail hz hs (fun k => (b k).run id)
    (fun k => (b k).bound)).2).1
  have h₂ := (abs_le.mp (b 2).bound).1
  norm_num at h₂
  have h₃ := mul_le_mul_of_nonneg_left h₂ (proposals_nonneg hz 2)
  unfold Family.mean
  linarith [h.clear hs hx hu,h.one hz hm,proposals_le_pow hz 2,
    mul_le_mul_of_nonneg_right hs (sq_nonneg z)]

theorem positive (h : Reduced agg m x b) (hz : 0 ≤ z) (hs : z ≤ 1/32)
    (hm : 0 ≤ m) (hx : 0 < x) (hu : x ≤ 1)
    (hl : 4*(16*z*m + 97*z^2) ≤ x) : 0 < b.mean z :=
  lt_of_le_of_lt (by linarith) (h.bound hz hs hm hx hu)

end Reduced

theorem Short.positive {b : Family} {agg : Bool} {z m x : ℝ}
    (h : Short agg m x b) (hz : 0 ≤ z) (hs : z ≤ 1/32)
    (hm : 0 ≤ m) (hx : 0 < x) (hu : x ≤ 1)
    (hl : 4*(16*z*m + 97*z^2) ≤ x) : 0 < b.mean z :=
  h.reduced.positive hz hs hm hx hu hl

/-- Strict empirical victories for each true split imply unique recovery
of the species topology. -/
theorem unanimous {α Ω : Type*} [Finite α] [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {W : ℕ → Ω → Weights α} {B : Geometry.Topology α}
    (hm : ∀ i A C, Measurable (fun ω => W i ω A C))
    (h : ∀ f : Frame α, f.Shows B →
      ∀ᵐ ω ∂μ, ∀ᶠ n in atTop, 0 < sampleMean (difference W f) ω n) :
    Selects μ W (fun T => T = B) := by
  suffices hs : ∀ᵐ ω ∂μ, ∀ᶠ n in atTop, Wins (fun T => T = B) (scores W ω n) from
    ⟨hs,probability_limit (measurable_wins hm) hs⟩
  have hall : ∀ᵐ ω ∂μ, ∀ᶠ n in atTop, ∀ f : Frame α, f.Shows B →
      0 < sampleMean (difference W f) ω n := by
    simp only [eventually_all]
    exact h
  filter_upwards [hall] with ω hw
  filter_upwards [hw] with n hn
  intro T ht
  by_contra hne
  obtain ⟨f,hf,hg⟩ := Frame.witness (Ne.symm hne)
  have hpos : 0 < scores W ω n B - scores W ω n T := by
    rw [scores_sub]
    exact mul_pos (by norm_num) (Finset.sum_pos
      (fun f hf => hn f (mem_disagreements.mp hf).1)
      ⟨f,mem_disagreements.mpr ⟨hf,hg⟩⟩)
  exact (not_lt.mpr (ht B)) (sub_pos.mp hpos)

theorem reduced_recovery {α Ω : Type*} [Finite α] [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {W : ℕ → Ω → Weights α} {B : Geometry.Topology α}
    {agg : Bool} {z m x : ℝ} (hz : 0 ≤ z) (hs : z ≤ 1/32) (hm : 0 ≤ m)
    (hx : 0 < x) (hu : x ≤ 1) (hl : 4*(16*z*m + 97*z^2) ≤ x)
    (hw : ∀ i A C, Measurable (fun ω => W i ω A C))
    (ho : ∀ f : Frame α, f.Shows B → ∃ b, Reduced agg m x b ∧
      Replicates μ (difference W f) (b.events z)) : Selects μ W (fun T => T = B) := by
  apply unanimous hw
  intro f hf
  obtain ⟨b,hb,he⟩ := ho f hf
  filter_upwards [b.sample_limit hz hs he] with ω hω
  exact (tendsto_order.mp hω).1 0 (hb.positive hz hs hm hx hu hl)

theorem quadratic_recovery {α Ω : Type*} [Finite α] [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {W : ℕ → Ω → Weights α} {B : Geometry.Topology α}
    {agg : Bool} {z m x : ℝ} (hz : 0 ≤ z) (hs : z ≤ 1/32) (hm : 0 ≤ m)
    (hx : 0 < x) (hu : x ≤ 1) (hl : 4*(16*z*m + 97*z^2) ≤ x)
    (hw : ∀ i A C, Measurable (fun ω => W i ω A C))
    (ho : ∀ f : Frame α, f.Shows B → ∃ b, Short agg m x b ∧
      Replicates μ (difference W f) (b.events z)) : Selects μ W (fun T => T = B) := by
  refine reduced_recovery (agg := agg) hz hs hm hx hu hl hw ?_
  intro f hf
  obtain ⟨b,hb,hr⟩ := ho f hf
  exact ⟨b,hb.reduced,hr⟩

end LocusQuartets
