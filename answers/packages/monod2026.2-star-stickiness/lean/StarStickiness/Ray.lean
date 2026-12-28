module

public import StarStickiness.Pairs

@[expose] public noncomputable section

namespace StarStickinessDraft

open Finset Filter
open scoped BigOperators Topology Classical

variable {E X I : Type*} [DecidableEq E] [DecidableEq X] [Fintype I]

theorem ultra_ray [Fintype X] {w : Finset (LeafPair X)} (hw : PartitionSet w)
    {t : ℝ} (ht : 0 ≤ t) : Ultra (ray w t) := by
  intro a b c hab hac hbc
  unfold ray
  by_cases h : pairOf a b hab ∈ w
  · rw [ite_eq_left h]
    by_cases h' : pairOf b c hbc ∈ w
    · rw [ite_eq_left h',ite_eq_left (partition_iff.mp hw a b c hab hac hbc h h'),max_self]
    rw [ite_eq_right h']
    apply le_max_of_le_right
    split <;> linarith
  rw [ite_eq_right h]
  apply le_max_of_le_left
  split <;> linarith

theorem ray_positive [Fintype E] {w : Finset E} (h : w.Nonempty) (h' : w ≠ univ)
    {t : ℝ} (ht : 0 < t) : 0 < Radius (ray w t) := by
  obtain ⟨e,he⟩ := h
  obtain ⟨f,-,hf⟩ := not_subset.mp fun h0 => h' (Subset.antisymm (subset_univ _) h0)
  apply lt_of_lt_of_le _ (diff_le (ray w t) f e)
  simpa [ray,hf,he] using ht

theorem small_positive : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := self_mem_nhdsWithin

variable [Fintype E] [Nonempty E]

def shift (y : E → ℝ) (w : Finset E) (t : ℝ) (e : E) : ℝ := y e - ray w t e

theorem small_lower (y : E → ℝ) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ e, e ∉ MinimumSet y → lo y + t ≤ y e := by
  apply eventually_all.mpr
  intro e
  by_cases h : e ∈ MinimumSet y
  · exact Eventually.of_forall fun _ he => False.elim (he h)
  have hlt : lo y < y e := lt_of_le_of_ne (lo_le _ _) (fun eq => h (mem_min.mpr eq.symm))
  filter_upwards [Ioc_mem_nhdsGT (sub_pos.mpr hlt)] with t ht _
  linarith [ht.2]

theorem small_upper (y : E → ℝ) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ e, e ∉ MaximumSet y → y e + t ≤ hi y := by
  apply eventually_all.mpr
  intro e
  by_cases h : e ∈ MaximumSet y
  · exact Eventually.of_forall fun _ he => False.elim (he h)
  have hlt : y e < hi y := lt_of_le_of_ne (le_hi _ _) (fun eq => h (mem_max.mpr eq))
  filter_upwards [Ioc_mem_nhdsGT (sub_pos.mpr hlt)] with t ht _
  linarith [ht.2]

theorem shift_lo (y : E → ℝ) (w : Finset E) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, lo (shift y w t) =
       lo y + t * (if MinimumSet y ⊆ w then 1 else 0) := by
  filter_upwards [small_positive,small_lower y] with t ht gap
  by_cases h : MinimumSet y ⊆ w
  · obtain ⟨e,he⟩ := min_ne y
    have hm : ∀ f, shift y w t e ≤ shift y w t f := by
      intro f
      simp only [shift,ray,ite_eq_left (h he), mem_min.mp he]
      split
      · linarith [lo_le y f]
      rename_i hf
      linarith [gap f (fun h0 => hf (h h0))]
    simp [lo_eq hm,shift,ray,h,h he,mem_min.mp he]
  obtain ⟨e,he,he'⟩ := not_subset.mp h
  have hm : ∀ f, shift y w t e ≤ shift y w t f := by
    intro f
    simp only [shift,ray,ite_eq_right he',mem_min.mp he]
    split <;> linarith [lo_le y f]
  simp [lo_eq hm,shift,ray,h,he',mem_min.mp he]

theorem shift_hi (y : E → ℝ) (w : Finset E) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, hi (shift y w t) =
       hi y + t * (if (MaximumSet y ∩ w).Nonempty then 1 else 0) := by
  filter_upwards [small_positive,small_upper y] with t ht gap
  by_cases h : (MaximumSet y ∩ w).Nonempty
  · obtain ⟨e,he⟩ := h
    obtain ⟨hm,hw⟩ := mem_inter.mp he
    have hx : ∀ f, shift y w t f ≤ shift y w t e := by
      intro f
      simp only [shift,ray,ite_eq_left hw,mem_max.mp hm]
      split <;> linarith [le_hi y f]
    simp [hi_eq hx,shift,ray,hw,mem_max.mp hm,show (MaximumSet y ∩ w).Nonempty from ⟨e,he⟩]
  obtain ⟨e,he⟩ := max_ne y
  have he' : e ∉ w := fun hw => h ⟨e,mem_inter.mpr ⟨he,hw⟩⟩
  have hm : ∀ f, shift y w t f ≤ shift y w t e := by
    intro f
    simp only [shift,ray,ite_eq_right he',mem_max.mp he]
    split
    · rename_i hf
      linarith [gap f (fun h0 => h ⟨f,mem_inter.mpr ⟨h0,hf⟩⟩)]
    linarith [le_hi y f]
  simp [hi_eq hm,shift,ray,h,he',mem_max.mp he]

theorem Proofs.ray_distance (y : E → ℝ) (w : Finset E) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, Radius (fun e => ray w t e - y e) =
      Radius y + t * RayDifference y w := by
  filter_upwards [shift_lo y w,shift_hi y w] with t hmin hmax
  rw [show (fun e => ray w t e - y e) = (fun e => -shift y w t e) by
    funext e; simp [shift],radius_neg,radius_eq,hmin,hmax,radius_eq]
  unfold RayDifference
  ring

theorem Proofs.ray_loss (weight : I → ℝ) (data : I → E → ℝ) (w : Finset E) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, SampleLoss weight data (ray w t) =
      SampleLoss weight data 0 + t * (2 * SampleSlope weight data w +
        t * rayQuadratic weight data w) := by
  filter_upwards [eventually_all.mpr (fun i => Proofs.ray_distance (data i) w)] with t ht
  rw [loss_zero]
  unfold SampleLoss SampleSlope rayQuadratic
  simp only [mul_sum,← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  rw [ht i]
  ring

theorem ray_local_necessary (weight : I → ℝ) (data : I → E → ℝ) (w : Finset E)
    (h : ∀ᶠ t : ℝ in 𝓝[>] 0, SampleLoss weight data 0 ≤ SampleLoss weight data (ray w t)) :
    0 ≤ SampleSlope weight data w := by
  have hlim : Tendsto (fun t : ℝ => 2 * SampleSlope weight data w +
      t * rayQuadratic weight data w) (𝓝[>] 0) (𝓝 (2 * SampleSlope weight data w)) := by
    have hl : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) :=
      tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
    simpa using (tendsto_const_nhds (x := 2 * SampleSlope weight data w)
      (f := 𝓝[>] (0 : ℝ))).add
      (hl.mul_const (rayQuadratic weight data w))
  suffices h' : 0 ≤ 2 * SampleSlope weight data w by linarith
  apply ge_of_tendsto hlim
  filter_upwards [Proofs.ray_loss weight data w,small_positive,h] with t he ht hle
  exact nonneg_of_mul_nonneg_right
    ((le_add_iff_nonneg_right _).mp (hle.trans_eq he)) ht

theorem ray_necessary (weight : I → ℝ) (data : I → E → ℝ) (w : Finset E)
    (h : ∀ t, 0 < t → SampleLoss weight data 0 ≤ SampleLoss weight data (ray w t)) :
    0 ≤ SampleSlope weight data w :=
  ray_local_necessary _ _ _ (small_positive.mono fun t ht => h t ht)

end StarStickinessDraft
