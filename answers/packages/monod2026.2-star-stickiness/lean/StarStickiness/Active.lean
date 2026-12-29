module

public import StarStickiness.Unique

@[expose] public noncomputable section

namespace StarStickinessDraft

open Finset Filter
open scoped BigOperators Topology Classical

variable {I E X : Type*} [Fintype I] [DecidableEq X]

theorem loss_shift (weight : I → ℝ) (data : I → E → ℝ) (z u : E → ℝ) :
    SampleLoss weight (centered data z) u = SampleLoss weight data (z + u) := by
  apply sum_congr rfl
  intro i _
  have h : (fun e => u e - centered data z i e) = (fun e => (z + u) e - data i e) := by
    funext e
    simp only [centered,residual,Pi.add_apply]
    ring
  rw [h]

theorem loss_center (weight : I → ℝ) (data : I → E → ℝ) (z : E → ℝ) :
    SampleLoss weight (centered data z) 0 = SampleLoss weight data z := by
  rw [loss_shift,add_zero]

section Perturb
variable [DecidableEq E]

theorem lower_step (z : E → ℝ) (w : Finset E) (f g : E) {t : ℝ} (ht : 0 ≤ t) :
    max (z f) (z g) - t ≤ max ((z + ray w t) f) ((z + ray w t) g) := by
  have h (v : E) : z v - t ≤ (z + ray w t) v := by
    rw [Pi.add_apply,ray]
    split <;> linarith
  rw [← max_sub_sub_right]
  exact max_le_max (h _) (h _)

theorem active_direction (z : E → ℝ) (w : Finset E) (e f g : E)
    (h : z e ≤ max (z f) (z g)) (ha : activeRule z w e f g) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, (z + ray w t) e ≤ max ((z + ray w t) f) ((z + ray w t) g) := by
  by_cases hw : e ∈ w
  · filter_upwards [small_positive] with t ht
    apply le_trans _ (lower_step z w f g ht.le)
    simpa [ray,hw,sub_eq_add_neg] using (sub_le_sub_right h t)
  rcases h.eq_or_lt with he|hlt
  · filter_upwards with t
    rw [Pi.add_apply,ray,ite_eq_right hw,add_zero]
    rcases ha he hw with ⟨hf,hf'⟩|⟨hg,hg'⟩
    · apply le_max_of_le_left
      simp [ray,hf',hf]
    apply le_max_of_le_right
    simp [ray,hg',hg]
  filter_upwards [Ioc_mem_nhdsGT (sub_pos.mpr hlt)] with t ht
  apply le_trans _ (lower_step z w f g ht.1.le)
  rw [Pi.add_apply,ray,ite_eq_right hw]
  linarith [ht.2]

theorem retained_input (z : E → ℝ) (w : Finset E) (e f : E) {t : ℝ} (ht : 0 < t)
    (h : z f ≤ z e) (h' : z e ≤ (z + ray w t) f) : z f = z e ∧ f ∉ w := by
  rw [Pi.add_apply,ray] at h'
  split at h'
  · linarith
  rename_i hf
  exact ⟨by linarith,hf⟩

end Perturb

theorem Proofs.active_iff_ray [Fintype X] {z : LeafPair X → ℝ} (hz : Ultra z) (w : Finset (LeafPair X)) :
    active z w ↔ ∀ᶠ t : ℝ in 𝓝[>] 0, Ultra (z + ray w t) := by
  constructor
  · intro h
    unfold Ultra
    simp only [Filter.eventually_all]
    exact fun a b c p q r => active_direction _ _ _ _ _ (hz a b c p q r) (h a b c p q r)
  intro h a b c hab hac hbc he hw
  obtain ⟨t,ht,hU⟩ := (small_positive.and h).exists
  have hle := hU a b c hab hac hbc
  rw [Pi.add_apply,ray,ite_eq_right hw,add_zero] at hle
  obtain ⟨hf,hg⟩ := max_le_iff.mp he.ge
  exact (le_max_iff.mp hle).imp (retained_input z w _ _ ht hf) (retained_input z w _ _ ht hg)

variable [Fintype X]

theorem extremal_move {E : Type*} [Fintype E] [Nonempty E] (z y : E → ℝ) {e f : E}
    (he : e ∈ MaximumSet (residual y z)) (hf : z f ≤ z e) (hy : y e ≤ y f) :
    z f = z e ∧ f ∈ MaximumSet (residual y z) := by
  have h := le_hi (residual y z) f
  rw [← mem_max.mp he] at h
  unfold residual at h
  refine ⟨by linarith,mem_max.mpr ?_⟩
  rw [← mem_max.mp he]
  unfold residual
  linarith

theorem max_transfer [Nonempty (LeafPair X)] {y : LeafPair X → ℝ} (hy : Ultra y)
    (z : LeafPair X → ℝ) (a b c : X) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (he : z (pairOf a c hac) = max (z (pairOf a b hab)) (z (pairOf b c hbc)))
    (hw : pairOf a c hac ∈ MaximumSet (residual y z)) :
    (z (pairOf a b hab) = z (pairOf a c hac) ∧ pairOf a b hab ∈ MaximumSet (residual y z)) ∨
    (z (pairOf b c hbc) = z (pairOf a c hac) ∧ pairOf b c hbc ∈ MaximumSet (residual y z)) := by
  obtain ⟨hf,hg⟩ := max_le_iff.mp he.ge
  exact (le_max_iff.mp (hy a b c hab hac hbc)).imp
    (extremal_move z y hw hf) (extremal_move z y hw hg)

theorem away_max_active [Nonempty (LeafPair X)] {y : LeafPair X → ℝ} (hy : Ultra y)
    (z : LeafPair X → ℝ) : active z (MaximumSet (residual y z))ᶜ := by
  intro a b c hab hac hbc he hw
  simp only [mem_compl,not_not] at hw ⊢
  exact max_transfer hy z a b c hab hac hbc he hw

def enlarge (data : I → LeafPair X → ℝ) (z : LeafPair X → ℝ) (w : Finset (LeafPair X)) :=
  univ.filter fun e => ∀ i, e ∈ MaximumSet (centered data z i) →
    (MaximumSet (centered data z i) ∩ w).Nonempty

theorem enlarge_includes (data : I → LeafPair X → ℝ) (z : LeafPair X → ℝ)
    (w : Finset (LeafPair X)) : w ⊆ enlarge data z w :=
  fun e he => mem_filter.mpr ⟨mem_univ _,fun _ hm => ⟨e,mem_inter.mpr ⟨hm,he⟩⟩⟩

theorem enlarge_active [Nonempty (LeafPair X)] (data : I → LeafPair X → ℝ)
    (hu : ∀ i, Ultra (data i)) (z : LeafPair X → ℝ) (w : Finset (LeafPair X)) :
    active z (enlarge data z w) := by
  intro a b c hab hac hbc he hw
  have hh : ¬ ∀ i, pairOf a c hac ∈ MaximumSet (centered data z i) →
      (MaximumSet (centered data z i) ∩ w).Nonempty :=
    fun h => hw (mem_filter.mpr ⟨mem_univ _,h⟩)
  obtain ⟨i,hi'⟩ := not_forall.mp hh
  obtain ⟨hi',hne⟩ := not_imp.mp hi'
  have forbid {v} (hv : v ∈ MaximumSet (residual (data i) z)) : v ∉ enlarge data z w :=
    fun hw' => hne ((mem_filter.mp hw').2 i hv)
  exact (max_transfer (hu i) z a b c hab hac hbc he hi').imp
    (fun h => ⟨h.1,forbid h.2⟩) (fun h => ⟨h.1,forbid h.2⟩)

theorem enlarge_slope [Nonempty (LeafPair X)] (weight : I → ℝ)
    (data : I → LeafPair X → ℝ) (hw : ∀ i, 0 ≤ weight i)
    (z : LeafPair X → ℝ) (w : Finset (LeafPair X)) :
    SampleSlope weight (centered data z) (enlarge data z w) ≤ SampleSlope weight (centered data z) w := by
  have hsub := enlarge_includes data z w
  apply sum_le_sum
  intro i _
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg (hw i) (radius_nn _))
  have hh : (MaximumSet (centered data z i) ∩ enlarge data z w).Nonempty ↔
      (MaximumSet (centered data z i) ∩ w).Nonempty := by
    constructor
    · rintro ⟨e,he⟩
      exact (mem_filter.mp (mem_inter.mp he).2).2 i (mem_inter.mp he).1
    rintro ⟨e,he⟩
    exact ⟨e,mem_inter.mpr ⟨(mem_inter.mp he).1,hsub (mem_inter.mp he).2⟩⟩
  unfold RayDifference
  rw [if_congr hh rfl rfl]
  apply sub_le_sub_left
  split
  · rename_i h
    rw [ite_eq_left (h.trans hsub)]
  split <;> simp

end StarStickinessDraft
