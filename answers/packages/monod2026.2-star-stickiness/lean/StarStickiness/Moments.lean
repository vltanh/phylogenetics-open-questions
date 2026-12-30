module

public import StarStickiness.Triangle

@[expose] public noncomputable section

namespace StarStickinessDraft

open Finset Filter
open scoped BigOperators Topology Classical

open MeasureTheory

variable {E X : Type*} [Fintype E]

theorem measurable_radius : Measurable (fun y : E → ℝ => Radius y) := by
  have hm : Measurable (fun y : E → ℝ => ⨆ e, y e) :=
    Measurable.iSup (fun e => measurable_pi_apply e)
  have hn : Measurable (fun y : E → ℝ => ⨅ e, y e) :=
    Measurable.iInf (fun e => measurable_pi_apply e)
  exact hm.sub hn

theorem measurable_maximum (e : E) :
    MeasurableSet {y : E → ℝ | e ∈ MaximumSet y} := by
  simp only [MaximumSet,mem_filter,mem_univ,true_and,Set.ofPred_forall]
  exact MeasurableSet.iInter fun f => measurableSet_le (measurable_pi_apply f) (measurable_pi_apply e)

theorem measurable_minimum (e : E) :
    MeasurableSet {y : E → ℝ | e ∈ MinimumSet y} := by
  simp only [MinimumSet,mem_filter,mem_univ,true_and,Set.ofPred_forall]
  exact MeasurableSet.iInter fun f => measurableSet_le (measurable_pi_apply e) (measurable_pi_apply f)

theorem measurable_difference [DecidableEq E] (w : Finset E) :
    Measurable (fun y : E → ℝ => RayDifference y w) := by
  have hh : MeasurableSet {y : E → ℝ | (MaximumSet y ∩ w).Nonempty} := by
    have he : {y : E → ℝ | (MaximumSet y ∩ w).Nonempty} =
        ⋃ e : w, {y : E → ℝ | e.val ∈ MaximumSet y} := by
      ext y
      simp only [Set.mem_ofPred_eq,Set.mem_iUnion]
      constructor
      · rintro ⟨e,he⟩
        exact ⟨⟨e,(mem_inter.mp he).2⟩,(mem_inter.mp he).1⟩
      rintro ⟨e,he⟩
      exact ⟨_,mem_inter.mpr ⟨he,e.2⟩⟩
    rw [he]
    exact MeasurableSet.iUnion fun e => measurable_maximum _
  have hh' : MeasurableSet {y : E → ℝ | MinimumSet y ⊆ w} := by
    have he : {y : E → ℝ | MinimumSet y ⊆ w} =
        ⋂ e : ↥(wᶜ), {y : E → ℝ | e.val ∈ MinimumSet y}ᶜ := by
      ext y
      simp only [Set.mem_ofPred_eq,Set.mem_iInter,Set.mem_compl_iff]
      constructor
      · exact fun h e he => mem_compl.mp e.2 (h he)
      intro h e he
      exact by_contra fun hn => h ⟨e,mem_compl.mpr hn⟩ he
    rw [he]
    exact MeasurableSet.iInter fun e => (measurable_minimum _).compl
  unfold RayDifference
  exact (Measurable.ite hh (measurable_const (a := (1 : ℝ))) (measurable_const (a := 0))).sub
    (Measurable.ite hh' measurable_const measurable_const)

theorem measurable_cut [DecidableEq E] (w : Finset E) : Measurable (cutValue w) :=
  measurable_radius.mul (measurable_difference w)

variable [Nonempty E]

theorem cut_abs [DecidableEq E] (w : Finset E) (y : E → ℝ) : |cutValue w y| ≤ Radius y := by
  unfold cutValue RayDifference
  split_ifs <;> simp [abs_of_nonneg (radius_nn y),radius_nn y]

theorem integral_radius (law : Measure (E → ℝ)) [IsFiniteMeasure law]
    (h2 : Integrable (fun y => Radius y ^ 2) law) : Integrable Radius law := by
  apply ((integrable_const (1 : ℝ)).add h2).mono' measurable_radius.aestronglyMeasurable
  filter_upwards with y
  rw [Real.norm_eq_abs,abs_of_nonneg (radius_nn _)]
  change Radius y ≤ 1 + Radius y ^ 2
  nlinarith [sq_nonneg (Radius y-1)]

theorem integral_cut [DecidableEq E] (law : Measure (E → ℝ)) (hr : Integrable Radius law)
    (w : Finset E) : Integrable (cutValue w) law := by
  apply hr.mono' (measurable_cut w).aestronglyMeasurable
  filter_upwards with y
  rw [Real.norm_eq_abs]
  exact cut_abs w y

def squareAt (u y : E → ℝ) : ℝ := Radius (fun e => u e - y e) ^ 2

omit [Nonempty E] in
theorem measurable_square (u : E → ℝ) : Measurable (squareAt u) := by
  have h : Measurable (fun y : E → ℝ => fun e => u e - y e) :=
    Measurable.of_eval fun e => measurable_const.sub (measurable_pi_apply e)
  exact (measurable_radius.comp h).pow_const 2

theorem integral_square (law : Measure (E → ℝ)) [IsFiniteMeasure law]
    (h2 : Integrable (fun y => Radius y ^ 2) law) (u : E → ℝ) :
    Integrable (squareAt u) law := by
  apply ((integrable_const (2 * Radius u ^ 2)).add (h2.const_mul 2)).mono'
    (measurable_square u).aestronglyMeasurable
  filter_upwards with y
  rw [Real.norm_eq_abs,squareAt,abs_of_nonneg (sq_nonneg _)]
  have hh := pow_le_pow_left₀ (radius_nn _) (radius_sub u y) 2
  change _ ≤ 2 * Radius u ^ 2 + 2 * Radius y ^ 2
  nlinarith [sq_nonneg (Radius u - Radius y)]

theorem population_zero (law : Measure (E → ℝ)) :
    PopulationLoss law 0 = ∫ y, Radius y ^ 2 ∂law := by
  simp [PopulationLoss,radius_neg]

variable [DecidableEq X]

theorem measurable_relabel (p : Equiv.Perm X) : Measurable (relabel p) :=
  Measurable.of_eval fun e => measurable_pi_apply (relabelPair p e)

variable [Fintype X]

theorem orbit_integral (law : Measure (LeafPair X → ℝ))
    (hperm : ∀ p : Equiv.Perm X, Measure.map (relabel p) law = law)
    (f : (LeafPair X → ℝ) → ℝ) (hf : Integrable f law) :
    Integrable (fun y => ∑ p : Equiv.Perm X, f (relabel p y)) law ∧
    (∫ y, ∑ p : Equiv.Perm X, f (relabel p y) ∂law) =
      (Fintype.card (Equiv.Perm X) : ℝ) * ∫ y, f y ∂law := by
  have hm (p : Equiv.Perm X) : MeasurePreserving (relabel p) law law :=
    ⟨measurable_relabel p,hperm p⟩
  have hi (p : Equiv.Perm X) : Integrable (fun y => f (relabel p y)) law :=
    (hm p).integrable_comp_of_integrable hf
  have he (p : Equiv.Perm X) : (∫ y, f (relabel p y) ∂law) = ∫ y, f y ∂law := by
    have hf' : Integrable f (Measure.map (relabel p) law) := by rw [hperm]; exact hf
    rw [← integral_map (measurable_relabel p).aemeasurable hf'.aestronglyMeasurable,hperm]
  refine ⟨integrable_finsetSum _ (fun p _ => hi p),?_⟩
  rw [integral_finsetSum _ (fun p _ => hi p)]
  simp [he]

end StarStickinessDraft
