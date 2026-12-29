module

public import StarStickiness.Ray

@[expose] public noncomputable section

namespace StarStickinessDraft

open Finset Filter
open scoped BigOperators Topology Classical

variable {E I : Type*} [Fintype I] [Fintype E] [Nonempty E]

def highMin (y u : E → ℝ) : E := (exists_max_image _ u (min_ne y)).choose
def lowMax (y u : E → ℝ) : E := (exists_min_image _ u (max_ne y)).choose

theorem high_spec (y u : E → ℝ) :
    highMin y u ∈ MinimumSet y ∧ ∀ a ∈ MinimumSet y, u a ≤ u (highMin y u) :=
  (exists_max_image _ u (min_ne y)).choose_spec

theorem low_spec (y u : E → ℝ) :
    lowMax y u ∈ MaximumSet y ∧ ∀ b ∈ MaximumSet y, u (lowMax y u) ≤ u b :=
  (exists_min_image _ u (max_ne y)).choose_spec

def contrast (y u : E → ℝ) : ℝ := u (highMin y u) - u (lowMax y u)

theorem distance_support (y u : E → ℝ) :
    Radius y + contrast y u ≤ Radius (fun e => u e - y e) := by
  have h := diff_le (fun e => u e - y e) (highMin y u) (lowMax y u)
  rw [mem_min.mp (high_spec y u).1,mem_max.mp (low_spec y u).1] at h
  unfold contrast
  rw [radius_eq y]
  linarith

def linearTerm (weight : I → ℝ) (data : I → E → ℝ) (u : E → ℝ) : ℝ :=
  ∑ i, weight i * Radius (data i) * contrast (data i) u

def clip (c : ℝ) (u : E → ℝ) (e : E) : ℝ := max c (u e)

structure Layer (u : E → ℝ) (c : ℝ) : Prop where
  lower : lo u < c
  next : ∀ e, e ∉ MinimumSet u → c ≤ u e
  member : ∃ e, u e = c

theorem first_layer {u : E → ℝ} (h : 0 < Radius u) : ∃ c, Layer u c := by
  obtain ⟨e,he⟩ := max_ne u
  have hu : lo u < hi u := sub_pos.mp h
  have hne : (univ.filter fun x => x ∉ MinimumSet u).Nonempty := by
    exact ⟨e,mem_filter.mpr ⟨mem_univ _, fun he' =>
      hu.ne ((mem_min.mp he').symm.trans (mem_max.mp he))⟩⟩
  obtain ⟨f,hf,hm⟩ := exists_min_image _ u hne
  exact ⟨u f, lt_of_le_of_ne (lo_le _ _)
      (fun heq => (mem_filter.mp hf).2 (mem_min.mpr heq.symm)),
    fun a ha => hm _ (mem_filter.mpr ⟨mem_univ _,ha⟩), f,rfl⟩

theorem Layer.lo_eq_clip {u : E → ℝ} {c : ℝ} (hc : Layer u c) : lo (clip c u) = c := by
  obtain ⟨e,he⟩ := hc.member
  have h : clip c u e = c := by simp [clip,he]
  exact (lo_eq fun f => h.le.trans (le_max_left c (u f))).trans h

theorem Layer.progress {u : E → ℝ} {c : ℝ} (hc : Layer u c) :
    Fintype.card E - (MinimumSet (clip c u)).card < Fintype.card E - (MinimumSet u).card := by
  have ha : MinimumSet u ⊆ MinimumSet (clip c u) := by
    intro x hx
    rw [mem_min,hc.lo_eq_clip,clip,mem_min.mp hx,max_eq_left hc.lower.le]
  obtain ⟨e,he⟩ := hc.member
  have hlt : (MinimumSet u).card < (MinimumSet (clip c u)).card :=
    card_lt_card ((ssubset_iff_of_subset ha).mpr
      ⟨e,mem_min.mpr (by simp [hc.lo_eq_clip,clip,he]),
       fun h => hc.lower.ne ((mem_min.mp h).symm.trans he)⟩)
  exact Nat.sub_lt_sub_left (hlt.trans_le (card_le_univ _)) hlt

theorem Layer.radius {u : E → ℝ} {c : ℝ} (hc : Layer u c) :
    Radius u = Radius (clip c u) + (c - lo u) := by
  obtain ⟨e,he⟩ := max_ne u
  obtain ⟨f,hf⟩ := hc.member
  have hle : c ≤ hi u := hf.ge.trans (le_hi _ _)
  have h : clip c u e = hi u := by rw [clip,mem_max.mp he,max_eq_right hle]
  have hmax : hi (clip c u) = hi u :=
    (hi_eq fun g => (max_le hle (le_hi u g)).trans h.ge).trans h
  rw [radius_eq,radius_eq,hmax,hc.lo_eq_clip]
  ring

variable [DecidableEq E]

theorem Layer.contrast {u : E → ℝ} {c : ℝ} (hc : Layer u c) (y : E → ℝ) :
    contrast y u = contrast y (clip c u) + (c - lo u) * RayDifference y (MinimumSet u) := by
  let a := highMin y u
  let b := lowMax y u
  let v := clip c u
  have ha : v (highMin y v) = v a := by
    apply le_antisymm
    · exact max_le_max_left _ ((high_spec y u).2 _ (high_spec y v).1)
    exact (high_spec y v).2 _ (high_spec y u).1
  have hb : v (lowMax y v) = v b := by
    apply le_antisymm
    · exact (low_spec y v).2 _ (low_spec y u).1
    exact max_le_max_left _ ((low_spec y u).2 _ (low_spec y v).1)
  have ah : v a = u a + (c - lo u) * (if MinimumSet y ⊆ MinimumSet u then 1 else 0) := by
    by_cases h : MinimumSet y ⊆ MinimumSet u
    · have e : u a = lo u := mem_min.mp (h (high_spec y u).1)
      simp only [v,clip,ite_eq_left h,e,max_eq_left hc.lower.le]
      ring
    obtain ⟨x,hx,hx'⟩ := not_subset.mp h
    have e : c ≤ u a := (hc.next x hx').trans ((high_spec y u).2 _ hx)
    simp [v,clip,show ¬ MinimumSet y ⊆ MinimumSet u from not_subset.mpr ⟨x,hx,hx'⟩,max_eq_right e]
  have bh : v b = u b + (c - lo u) *
      (if (MaximumSet y ∩ MinimumSet u).Nonempty then 1 else 0) := by
    by_cases h : (MaximumSet y ∩ MinimumSet u).Nonempty
    · obtain ⟨x,hx⟩ := h
      have e : u b = lo u := le_antisymm
        (((low_spec y u).2 _ (mem_inter.mp hx).1).trans (mem_min.mp (mem_inter.mp hx).2).le)
        (lo_le _ _)
      simp only [v,clip,ite_eq_left (show (MaximumSet y ∩ MinimumSet u).Nonempty from ⟨x,hx⟩),
        e,max_eq_left hc.lower.le]
      ring
    have e : c ≤ u b :=
      hc.next b fun he => h ⟨b,mem_inter.mpr ⟨(low_spec y u).1,he⟩⟩
    simp [v,clip,h,max_eq_right e]
  change u a - u b = v (highMin y v) - v (lowMax y v) + _
  rw [ha,hb,ah,bh]
  unfold RayDifference
  ring

theorem Layer.linear {u : E → ℝ} {c : ℝ} (hc : Layer u c)
    (weight : I → ℝ) (data : I → E → ℝ) :
    linearTerm weight data u = linearTerm weight data (clip c u) +
      (c - lo u) * SampleSlope weight data (MinimumSet u) := by
  unfold linearTerm SampleSlope
  rw [mul_sum,← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  rw [hc.contrast]
  ring

theorem linear_lower (weight : I → ℝ) (data : I → E → ℝ) (d : ℝ)
    (eligible : (E → ℝ) → Prop) (stable : ∀ u, eligible u → ∀ c, eligible (clip c u))
    (cuts : ∀ u, eligible u → 0 < Radius u → d ≤ SampleSlope weight data (MinimumSet u))
    (u : E → ℝ) (hu : eligible u) : d * Radius u ≤ linearTerm weight data u := by
  by_cases h : 0 < Radius u
  · obtain ⟨c,hc⟩ := first_layer h
    have ih := linear_lower weight data d eligible stable cuts (clip c u) (stable u hu c)
    have hs := mul_le_mul_of_nonneg_left (cuts _ hu h) (sub_nonneg.mpr hc.lower.le)
    rw [hc.linear,hc.radius]
    linarith
  have hz : Radius u = 0 := (not_lt.mp h).antisymm (radius_nn u)
  have hv (y : E → ℝ) : contrast y u = 0 :=
    sub_eq_zero.mpr (constant_of_radius hz _ _)
  simp [linearTerm,hv,hz]
termination_by Fintype.card E - (MinimumSet u).card
decreasing_by exact hc.progress

end StarStickinessDraft
