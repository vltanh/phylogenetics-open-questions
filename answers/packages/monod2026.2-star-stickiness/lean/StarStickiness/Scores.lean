module

public import StarStickiness.IID

@[expose] public noncomputable section

namespace StarStickinessDraft

open Finset Filter
open scoped BigOperators Topology Classical

open MeasureTheory ProbabilityTheory

variable {I E X : Type*} [Fintype I] [Fintype E] [Nonempty E] [DecidableEq E] [Fintype X] [DecidableEq X]

omit [Nonempty E] [DecidableEq E] in
theorem atomSet_measurable (z : E → ℝ) : MeasurableSet (atomSet z) :=
  measurableSet_eq_fun (measurable_radius.comp (measurable_center z)) measurable_const

omit [Nonempty E] in
theorem score_measurable (z : E → ℝ) (w : Finset E) : Measurable (cutScore z w) :=
  (measurable_cut w).comp (measurable_center z)

omit [Nonempty E] in
theorem score_mean (law : Measure (E → ℝ)) (z : E → ℝ) (w : Finset E) :
    (∫ y, cutScore z w y ∂law) = expectedSlope (law.map fun y => y-z) w :=
  (integral_map (measurable_center z).aemeasurable (measurable_cut w).aestronglyMeasurable).symm

theorem score_integrable (law : Measure (E → ℝ)) [IsFiniteMeasure law]
    (h2 : Integrable (fun y => Radius y ^ 2) law) (z : E → ℝ) (w : Finset E) :
    Integrable (cutScore z w) law ∧ Integrable (fun y => cutScore z w y ^ 2) law := by
  have hm : MeasurePreserving (fun y => y-z) law (law.map fun y => y-z) := ⟨measurable_center z,rfl⟩
  have h2' := shifted_moment law h2 z
  refine ⟨hm.integrable_comp_of_integrable (integral_cut _ (integral_radius _ h2') w),?_⟩
  apply (hm.integrable_comp_of_integrable h2').mono'
    ((score_measurable z w).pow_const 2).aestronglyMeasurable
  filter_upwards with y
  rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _),← sq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) (cut_abs _ _) _

omit [Nonempty E] in
theorem slope_score (x : ℕ → E → ℝ) (m : ℕ) (z : E → ℝ) (w : Finset E) :
    SampleSlope (fun _ : Fin m => 1) (centered (fun i : Fin m => x i.val) z) w =
    ∑ i ∈ range m, cutScore z w (x i) := by
  rw [← Fin.sum_univ_eq_sum_range (fun i => cutScore z w (x i))]
  simp only [SampleSlope,one_mul]
  rfl

theorem identified_atom (hn : 3 ≤ Fintype.card X)
    (x : ℕ → LeafPair X → ℝ) (m : ℕ) {z : LeafPair X → ℝ}
    (hz : Ultra z) (hu : ∀ i, Ultra (x i)) (h : empirical x m z)
    (ha : ∃ i : Fin m, x i.val ∈ atomSet z) : identified x m z := by
  obtain ⟨i,hi'⟩ := ha
  refine ⟨h,?_⟩
  rintro ⟨u,_,hr,he⟩
  have hb := Proofs.candidate_atom_gap hn (fun _ : Fin m => 1) (fun j : Fin m => x j.val)
    (fun _ => zero_le_one) (fun j => hu _) hz h i hi' u
  rw [he] at hb
  exact (not_lt.mpr hb) (lt_add_of_pos_right _ (by positivity))

theorem identified_strict (hn : 3 ≤ Fintype.card X)
    (x : ℕ → LeafPair X → ℝ) (m : ℕ) {z : LeafPair X → ℝ}
    (hz : Ultra z) (hu : ∀ i, Ultra (x i)) (h : empirical x m z)
    (hs : ∀ w, active z w → w.Nonempty → w ≠ univ → 0 < ∑ i ∈ range m, cutScore z w (x i)) :
    identified x m z := by
  by_cases ha : ∃ i : Fin m, x i.val ∈ atomSet z
  · exact identified_atom hn x m hz hu h ha
  have := inhabited_pairs hn
  let y : Fin m → LeafPair X → ℝ := fun i => x i.val
  have hnz (i : Fin m) : 0 < Radius (centered y z i) :=
    lt_of_le_of_ne (radius_nn _) (fun he => ha ⟨i,he.symm⟩)
  refine ⟨h,fun ht => ?_⟩
  obtain ⟨w,hw,he,hf,hc⟩ := (Proofs.nonunique_candidate hn (fun _ : Fin m => 1) y
    (fun _ => zero_le_one) (fun j => hu _) hz h (fun i _ => hnz i)).mp ht
  have hp := hs w hw he hf
  rw [← slope_score] at hp
  apply (not_le.mpr hp)
  apply sum_nonpos
  intro i _
  apply mul_nonpos_of_nonneg_of_nonpos (mul_nonneg zero_le_one (radius_nn _))
  unfold RayDifference
  split
  · rename_i hh
    rw [ite_eq_left (hc i zero_lt_one (hnz i) hh)]
    simp
  split <;> simp

theorem identified_direction (hn : 3 ≤ Fintype.card X)
    (x : ℕ → LeafPair X → ℝ) (m : ℕ) {z : LeafPair X → ℝ}
    (hz : Ultra z) (h : identified x m z)
    (w : Finset (LeafPair X)) (ha : active z w) (he : w.Nonempty) (hf : w ≠ univ)
    (hnz : ∀ i : Fin m, x i.val ∉ atomSet z) :
    ¬∀ i : Fin m, cutScore z w (x i.val) = 0 := by
  have := inhabited_pairs hn
  intro h0
  let y : Fin m → LeafPair X → ℝ := fun i => x i.val
  have hr (i : Fin m) : RayDifference (centered y z i) w = 0 :=
    (mul_eq_zero.mp (h0 i)).resolve_left (hnz i)
  obtain ⟨t,ht,hU,hl⟩ := (small_positive.and (((Proofs.active_iff_ray hz w).mp ha).and
    (Proofs.ray_loss (fun _ => 1) (centered y z) w))).exists
  simp only [SampleSlope,rayQuadratic,hr,mul_zero,zero_pow (by decide : 2 ≠ 0),
    sum_const_zero,add_zero] at hl
  rw [loss_shift,loss_center] at hl
  exact h.2 ⟨_,hU,by rw [add_sub_cancel_left];exact ray_positive he hf ht,hl⟩

end StarStickinessDraft
