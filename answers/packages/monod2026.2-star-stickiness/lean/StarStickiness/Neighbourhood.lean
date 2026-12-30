module

public import StarStickiness.Admixture

@[expose] public noncomputable section

namespace StarStickinessDraft

open Finset Filter MeasureTheory
open scoped BigOperators Topology Classical

variable {E I X Ω : Type*} [Fintype E] [Nonempty E] [Fintype I] [Fintype X] [DecidableEq X] [MeasurableSpace Ω]

theorem Proofs.positive_perturbations {G : Fan E} {law : Measure (E → ℝ)} {z : E → ℝ} :
    fanPerturb G law z ↔ ∀ y, onFan G y → ∃ ε : ℝ, 0 < ε ∧ ∀ t, 0 < t → t < ε →
      ∀ v, onFan G v → 0 < Radius (v-z) →
      0 < PopulationLoss law v - PopulationLoss law z + t * lossDelta z v y := by
  constructor
  · intro h y hy
    obtain ⟨ε,hε,he⟩ := h y hy
    exact ⟨ε,hε,fun t ht => he t ht.le⟩
  intro h y hy
  obtain ⟨ε,hε,he⟩ := h y hy
  refine ⟨ε,hε,fun t ht ht' v hv hp => ?_⟩
  rcases ht.eq_or_lt with h0|hpos
  · obtain ⟨s,hs,h'⟩ := h v hv
    have h1 := h' (s/2) (half_pos hs) (half_lt_self hs) v hv hp
    rw [lossDelta,sub_self,radius_zero,radius_symm z v] at h1
    rw [← h0,zero_mul,add_zero]
    linarith [mul_pos (half_pos hs) (sq_pos_of_pos hp)]
  exact he _ hpos ht' v hv hp

theorem pendant_direction (hn : 3 ≤ Fintype.card X) :
    ∃ d : LeafPair X → ℝ, unit d ∧
      ∀ (y : LeafPair X → ℝ) (t : ℝ), fourPoint y → fourPoint (along y d t) := by
  obtain ⟨p⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card (Fin 3) ≤ Fintype.card X by simpa using hn)
  let a := p 0
  let b := p 1
  let c := p 2
  have hab : a ≠ b := p.injective.ne (by decide : (0 : Fin 3) ≠ 1)
  have hac : a ≠ c := p.injective.ne (by decide : (0 : Fin 3) ≠ 2)
  have hbc : b ≠ c := p.injective.ne (by decide : (1 : Fin 3) ≠ 2)
  have : Nonempty (LeafPair X) := inhabited_pairs hn
  let d (e : LeafPair X) : ℝ := if a ∈ e.val then 1 else 0
  have hz : d (pairOf b c hbc) = 0 := by simp [d,pairOf,hab,hac]
  have hu : d (pairOf a b hab) = 1 := by simp [d,pairOf]
  refine ⟨d,⟨(lo_eq (u := d) (e := pairOf b c hbc) ?_).trans hz,
    (hi_eq (u := d) (e := pairOf a b hab) ?_).trans hu⟩,?_⟩
  · intro f
    rw [hz]
    unfold d
    split <;> norm_num
  · intro f
    rw [hu]
    unfold d
    split <;> norm_num
  let indicator (x : X) : ℝ := if a = x then 1 else 0
  have hd (i j : X) (hij : i ≠ j) : d (pairOf i j hij) = indicator i + indicator j := by
    by_cases hi : a = i
    · simp [d,pairOf,indicator,hi,hij]
    simp [d,pairOf,indicator,hi]
  intro y t h i j k l ij ik il jk jl kl
  simp only [along,hd,le_max_iff]
  rcases le_max_iff.mp (h i j k l ij ik il jk jl kl) with h1|h1
  · left
    linarith
  right
  linarith

theorem Proofs.palm_translation (hn : 3 ≤ Fintype.card X)
    (law : Measure (LeafPair X → ℝ)) [IsProbabilityMeasure law]
    (h2 : Integrable (fun y => Radius y ^ 2) law) (z : LeafPair X → ℝ) (hz : fourPoint z)
    (hm : ∀ v, fourPoint v → PopulationLoss law z ≤ PopulationLoss law v)
    (s : ℝ) (hs : 0 < s) :
    ∃ c : LeafPair X → ℝ, Measurable (fun y => y-c) ∧
      (∀ y, Radius (y-(y-c)) = s ∧ (fourPoint (y-c) ↔ fourPoint y)) ∧
      IsProbabilityMeasure (law.map fun y => y-c) ∧
      Integrable (fun y => Radius y ^ 2) (law.map fun y => y-c) ∧ fourPoint (z-c) ∧
      ∀ v, fourPoint v → PopulationLoss (law.map fun y => y-c) (z-c) ≤
        PopulationLoss (law.map fun y => y-c) v := by
  obtain ⟨d,hd,he⟩ := pendant_direction hn
  have : Nonempty (LeafPair X) := inhabited_pairs hn
  let c : LeafPair X → ℝ := fun e => s * d e
  have hp (y : LeafPair X → ℝ) (h : fourPoint y) : fourPoint (c+y) := by
    rw [show c+y = along y d s by ext e; simp only [Pi.add_apply,c,along,add_comm]]
    exact he _ _ h
  have hq (y : LeafPair X → ℝ) (h : fourPoint y) : fourPoint (y-c) := by
    rw [show y-c = along y d (-s) by ext e; simp only [Pi.sub_apply,c,along];ring]
    exact he _ _ h
  refine ⟨c,measurable_center c,fun y => ⟨?_,?_,hq y⟩,
    (Measure.isProbabilityMeasure_map_iff (measurable_center c).aemeasurable).mpr inferInstance,
    shifted_moment law h2 c,hq z hz,fun v hv => ?_⟩
  · rw [sub_sub_cancel,show c = along z d s-z by ext e; simp [along,c]]
    exact along_radius z hd hs.le
  · intro h
    simpa only [add_sub_cancel] using hp _ h
  rw [shift_population,shift_population,add_sub_cancel]
  exact hm _ (hp v hv)

theorem Proofs.palm_breakdown (hn : 3 ≤ Fintype.card X) (law : Measure (LeafPair X → ℝ))
    (z : LeafPair X → ℝ) (hz : fourPoint z) (r t : ℝ) (hr : 0 ≤ r) (ht : 0 < t) :
    ∃ y v, fourPoint y ∧ fourPoint v ∧ ∀ u, Radius (u-z) ≤ r →
      PopulationLoss law v + t * Radius (v-y)^2 < PopulationLoss law u + t * Radius (u-y)^2 := by
  have : Nonempty (LeafPair X) := inhabited_pairs hn
  obtain ⟨d,hd,he⟩ := pendant_direction hn
  let v := along z d (r+1)
  let a := PopulationLoss law v / t
  have ha : 0 ≤ a := div_nonneg (integral_nonneg fun _ => sq_nonneg _) ht.le
  let y := along z d (r+1+a)
  have h1 : Radius (v-y) = a := (orbit_segment z hd
    (show r+1 ≤ r+1+a by linarith)).trans (by ring)
  have hy : Radius (y-z) = r+1+a := along_radius z hd (by positivity)
  refine ⟨y,v,he _ _ hz,he _ _ hz,fun u hu => ?_⟩
  have hb : a+1 ≤ Radius (u-y) := by
    have h := radius_triangle y u z
    rw [hy,radius_symm y u] at h
    linarith
  have hc : t * a = PopulationLoss law v := mul_div_cancel₀ _ ht.ne'
  have hp : 0 ≤ PopulationLoss law u := integral_nonneg fun _ => sq_nonneg _
  rw [h1]
  have hh := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hb 2) ht.le
  linarith [mul_nonneg ht.le ha]

end StarStickinessDraft
