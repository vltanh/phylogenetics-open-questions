module

public import StarStickiness.Directions

@[expose] public noncomputable section

namespace StarStickinessDraft

open Finset Filter MeasureTheory
open scoped BigOperators Topology Classical

variable {E I X Ω : Type*} [Fintype E] [Nonempty E] [Fintype I] [Fintype X] [DecidableEq X] [MeasurableSpace Ω]

theorem radius_symm (u v : E → ℝ) : Radius (u-v) = Radius (v-u) := by
  rw [show u-v = (fun e => -(v-u) e) by ext; simp, radius_neg]

theorem radius_triangle (u v z : E → ℝ) : Radius (u-z) ≤ Radius (u-v) + Radius (v-z) := by
  apply radius_le
  intro e f
  have h := diff_le (u-v) e f
  have h' := diff_le (v-z) e f
  simp only [Pi.sub_apply] at h h' ⊢
  linarith

theorem along_radius (z : E → ℝ) {d : E → ℝ} (hu : unit d) {t : ℝ} (ht : 0 ≤ t) :
    Radius (along z d t-z) = t := by
  obtain ⟨a,b,ha,hb,-⟩ := unit_extrema hu
  refine le_antisymm (radius_le fun e f => ?_) ?_
  · have h := mul_le_mul_of_nonneg_left ((diff_le d e f).trans_eq (unit_radius hu)) ht
    simp only [Pi.sub_apply,along]
    linarith
  have h := diff_le (along z d t-z) b a
  simp only [Pi.sub_apply,along,ha,hb] at h
  linarith

theorem Proofs.along_distance (z : E → ℝ) {d : E → ℝ} (hu : unit d) (y : E → ℝ) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, Radius (along z d t-y) = Radius (y-z) + t * direction (y-z) d := by
  let a := highMin (y-z) d
  let b := lowMax (y-z) d
  have ha : (y-z) a = lo (y-z) := mem_min.mp (high_spec (y-z) d).1
  have hb : (y-z) b = hi (y-z) := mem_max.mp (low_spec (y-z) d).1
  filter_upwards [small_positive,small_lower (y-z),small_upper (y-z)] with t ht hl hh
  have ht' (e f : E) : t * (d e - d f) ≤ t :=
    by simpa using mul_le_mul_of_nonneg_left ((diff_le d e f).trans_eq (unit_radius hu)) ht.le
  have hu' (e : E) : (along z d t-y) e ≤ (along z d t-y) a := by
    by_cases h : e ∈ MinimumSet (y-z)
    · have h' : (y-z) e = (y-z) a := (mem_min.mp h).trans ha.symm
      have h'' : t * d e ≤ t * d a :=
        mul_le_mul_of_nonneg_left ((high_spec (y-z) d).2 _ h) ht.le
      simp only [Pi.sub_apply,along] at h' ⊢
      linarith
    have h' : (y-z) a + t ≤ (y-z) e := ha ▸ hl e h
    simp only [Pi.sub_apply,along] at h' ⊢
    linarith [ht' e a]
  have hl' (e : E) : (along z d t-y) b ≤ (along z d t-y) e := by
    by_cases h : e ∈ MaximumSet (y-z)
    · have h' : (y-z) e = (y-z) b := (mem_max.mp h).trans hb.symm
      have h'' : t * d b ≤ t * d e :=
        mul_le_mul_of_nonneg_left ((low_spec (y-z) d).2 _ h) ht.le
      simp only [Pi.sub_apply,along] at h' ⊢
      linarith
    have h' : (y-z) e + t ≤ (y-z) b := hb ▸ hh e h
    simp only [Pi.sub_apply,along] at h' ⊢
    linarith [ht' b e]
  rw [radius_eq,lo_eq hl',hi_eq hu',radius_eq,← ha,← hb,direction_contrast]
  change (along z d t-y) a - (along z d t-y) b = (y-z) b - (y-z) a + t * (d a - d b)
  simp only [Pi.sub_apply,along]
  ring

theorem Proofs.along_loss (weight : I → ℝ) (data : I → E → ℝ) (z : E → ℝ) {d : E → ℝ}
    (hu : unit d) : ∀ᶠ t : ℝ in 𝓝[>] 0, SampleLoss weight data (along z d t) =
      SampleLoss weight data z + t * (2 * finiteScore weight data z d +
        t * ∑ i, weight i * direction (data i - z) d ^ 2) := by
  filter_upwards [eventually_all.mpr fun i => Proofs.along_distance z hu (data i)] with t ht
  change (∑ i, weight i * Radius (along z d t-data i) ^ 2) =
    (∑ i, weight i * Radius (z-data i) ^ 2) + _
  simp only [finiteScore,mul_sum,← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [ht i,radius_symm z (data i),score]
  ring

theorem along_necessary {C : Finset (Facet E)} (weight : I → ℝ) (data : I → E → ℝ)
    {z d : E → ℝ} (h : coneOptimal C weight data z) (ht : tangent C z d) (hu : unit d) :
    0 ≤ finiteScore weight data z d := by
  let a := 2 * finiteScore weight data z d
  let b := ∑ i, weight i * direction (data i-z) d ^ 2
  have hlim : Tendsto (fun t : ℝ => a + t * b) (𝓝[>] 0) (𝓝 a) := by
    have hl : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) :=
      tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
    simpa using (tendsto_const_nhds (x := a) (f := 𝓝[>] (0 : ℝ))).add (hl.mul_const b)
  suffices h' : 0 ≤ a by unfold a at h';linarith
  apply ge_of_tendsto hlim
  filter_upwards [Proofs.along_loss weight data z hu,small_positive,eventually_fits ht] with t he hp hf
  exact nonneg_of_mul_nonneg_right
    ((le_add_iff_nonneg_right _).mp ((h _ hf).trans_eq he)) hp

end StarStickinessDraft
