module

public import StarStickiness.LawCandidate

@[expose] public noncomputable section

namespace StarStickinessDraft

open Finset Filter
open scoped BigOperators Topology Classical

open MeasureTheory

variable {E X : Type*} [Fintype E] [Nonempty E] [DecidableEq E] [Fintype X] [DecidableEq X]

theorem tie_closed (law : Measure (E → ℝ)) (u : E → ℝ)
    (ht : ∀ᵐ y ∂law, Radius (fun e => u e - y e) = Radius y) :
    closedUnder (lawArcs law) (MaximumSet u)ᶜ := by
  intro e he f hf
  apply mem_compl.mpr
  intro hmax
  have hlt : u e < u f := by
    rw [mem_max.mp hmax]
    exact lt_of_le_of_ne (le_hi _ _) (fun h => mem_compl.mp he (mem_max.mpr h))
  apply hf
  refine ⟨u f - u e,sub_pos.mpr hlt,?_⟩
  filter_upwards [ht] with y hy
  have hle := diff_le (fun x => u x - y x) f e
  rw [hy] at hle
  linarith

omit [Nonempty E] in
theorem law_step (law : Measure (E → ℝ)) (w : Finset E) (hc : closedUnder (lawArcs law) w)
    (e f : E) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ᵐ y ∂law,
      (ray w t f - y f) - (ray w t e - y e) ≤ Radius y := by
  by_cases he : e ∈ w
  · by_cases hf : f ∈ w
    · filter_upwards with t
      filter_upwards with y
      simp only [ray,ite_eq_left he,ite_eq_left hf]
      linarith [diff_le y e f]
    have h : ¬lawArcs law e f := fun h => hf (hc e he f h)
    obtain ⟨a,ha,hgap⟩ := not_not.mp h
    filter_upwards [Ioc_mem_nhdsGT ha] with t ht
    filter_upwards [hgap] with y hy
    simp only [ray,ite_eq_left he,ite_eq_right hf]
    linarith [ht.2]
  filter_upwards [small_positive] with t ht
  filter_upwards with y
  simp only [ray,ite_eq_right he]
  split <;> linarith [diff_le y e f]

theorem law_closed_ray (law : Measure (E → ℝ)) (w : Finset E)
    (hc : closedUnder (lawArcs law) w) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ᵐ y ∂law,
      Radius (fun e => ray w t e - y e) ≤ Radius y := by
  filter_upwards [eventually_all.mpr fun e =>
    eventually_all.mpr (law_step law w hc e)] with t ht
  filter_upwards [ae_all_iff.mpr fun e => ae_all_iff.mpr (ht e)] with y hy
  exact radius_le fun f e => hy e f

theorem law_closed_nonincrease (law : Measure (E → ℝ)) [IsFiniteMeasure law]
    (h2 : Integrable (fun y => Radius y ^ 2) law) (w : Finset E)
    (hc : closedUnder (lawArcs law) w) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, PopulationLoss law (ray w t) ≤ PopulationLoss law 0 := by
  filter_upwards [law_closed_ray law w hc] with t ht
  rw [population_zero]
  exact integral_mono_ae (integral_square law h2 _) h2 (ht.mono fun _ h =>
    pow_le_pow_left₀ (radius_nn _) h 2)

theorem law_flat_ray (hn : 3 ≤ Fintype.card X)
    (law : Measure (LeafPair X → ℝ)) [IsFiniteMeasure law]
    (h2 : Integrable (fun y => Radius y ^ 2) law) {z : LeafPair X → ℝ} (hz : Ultra z)
    (h : lawOptimal law z) (w : Finset (LeafPair X))
    (ha : active z w) (hc : closedUnder (lawArcs (law.map fun y => y-z)) w) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, Ultra (z + ray w t) ∧
      PopulationLoss law (z + ray w t) = PopulationLoss law z := by
  have := inhabited_pairs hn
  filter_upwards [(Proofs.active_iff_ray hz w).mp ha,
    law_closed_nonincrease _ (shifted_moment law h2 z) _ hc] with t ht he
  rw [center_population,shift_population] at he
  exact ⟨ht,he.antisymm (h _ ht)⟩

theorem Proofs.population_nonunique (hn : 3 ≤ Fintype.card X)
    (law : Measure (LeafPair X → ℝ)) [IsFiniteMeasure law]
    (hu : ∀ᵐ y ∂law, Ultra y)
    (h2 : Integrable (fun y => Radius y ^ 2) law) {z : LeafPair X → ℝ} (hz : Ultra z)
    (h : lawOptimal law z) :
    (∃ u, Ultra u ∧ 0 < Radius (u-z) ∧ PopulationLoss law u = PopulationLoss law z) ↔
      ∃ w, active z w ∧ w.Nonempty ∧ w ≠ univ ∧
        closedUnder (lawArcs (law.map fun y => y-z)) w := by
  have := inhabited_pairs hn
  constructor
  · rintro ⟨u,hU,hr,he⟩
    obtain ⟨e,he'⟩ := min_ne (u-z)
    have out : e ∉ MaximumSet (u-z) := fun hh =>
      (sub_pos.mp hr).ne ((mem_min.mp he').symm.trans (mem_max.mp hh))
    refine ⟨(MaximumSet (u-z))ᶜ,away_max_active hU z,⟨e,mem_compl.mpr out⟩,
      (compl_ne_univ_iff_nonempty _).mpr (max_ne _),?_⟩
    apply tie_closed
    apply law_tie _ (shifted_moment law h2 z)
    · intro v
      rw [center_population,shift_population]
      exact (Proofs.population_ambient hn law hu h2 hz).mp h _
    rw [center_population,shift_population,add_sub_cancel,he]
  rintro ⟨w,ha,he,hf,hc⟩
  obtain ⟨t,ht,hU,hf'⟩ := (small_positive.and
    (law_flat_ray hn law h2 hz h w ha hc)).exists
  exact ⟨z + ray w t,hU,by rw [add_sub_cancel_left]; exact ray_positive he hf ht,hf'⟩

theorem Proofs.population_test (hn : 3 ≤ Fintype.card X)
    (law : Measure (LeafPair X → ℝ)) [IsFiniteMeasure law]
    (hu : ∀ᵐ y ∂law, Ultra y)
    (h2 : Integrable (fun y => Radius y ^ 2) law) {z : LeafPair X → ℝ} (hz : Ultra z)
    (h : lawOptimal law z) :
    (∃ u, Ultra u ∧ 0 < Radius (u-z) ∧ PopulationLoss law u = PopulationLoss law z) ↔
      ∃ e, hull z (lawArcs (law.map fun y => y-z)) {e} ≠ univ := by
  rw [Proofs.population_nonunique hn law hu h2 hz h,seed_test]

end StarStickinessDraft
